import CriticalMixing.Core.Slow

/-!
# Vertices that have never been updated

`survive T k A` is the probability that at least `T` elements of `A` avoid `k` uniform draws from
`V`. `survive_le` compares it with the chain: a vertex that starts occupied and is never updated
stays occupied. `survive_lower` is the second moment bound, proved by propagating a quadratic
minorant of the indicator `1{|A| ≥ T}` through the recursion.
-/

noncomputable section

namespace CriticalMixing

open Finset Matrix Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The occupied vertices of a configuration. -/
def occ (σ : V → Bool) : Finset V := univ.filter fun v => σ v = true

/-- The indicator that at least `T` vertices are occupied. -/
def many (T : ℝ) (σ : V → Bool) : ℝ := if T ≤ (occ σ).card then 1 else 0

/-- The probability that at least `T` elements of `A` avoid `k` uniform draws from `V`. -/
def survive (T : ℝ) : ℕ → Finset V → ℝ
  | 0, A => if T ≤ A.card then 1 else 0
  | k + 1, A => (∑ v, survive T k (A.erase v)) / Fintype.card V

theorem survive_mono (T : ℝ) (k : ℕ) {A B : Finset V} (h : A ⊆ B) :
    survive T k A ≤ survive T k B := by
  induction k generalizing A B with
  | zero =>
    simp only [survive]
    have hc : (A.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card h
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hc) h2
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    simp only [survive]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun v _ => ih (Finset.erase_subset_erase v h)) (Nat.cast_nonneg _)

/-- The chain has at least as many occupied vertices as there are untouched ones. -/
theorem survive_le {w : (V → Bool) → ℝ} (hw : IsWeight w) (T : ℝ) (k : ℕ) :
    ∀ σ, w σ ≠ 0 → survive T k (occ σ) ≤ ((glauber w ^ k) *ᵥ many T) σ := by
  induction k with
  | zero => intro σ _; simp [survive, many]
  | succ k ih =>
    intro σ h0
    rw [pow_succ_mulVec, glauber_mulVec, survive]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
    rw [condExp, le_div_iff₀ (fiber_pos hw.nonneg v h0), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm]
    by_cases h1 : w (update σ v b) = 0
    · simp [h1]
    · refine mul_le_mul_of_nonneg_left (le_trans (survive_mono T k ?_) (ih _ h1)) (hw.nonneg _)
      intro u hu
      simp only [occ, mem_erase, mem_filter, mem_univ, true_and] at hu ⊢
      rw [update_of_ne hu.1]; exact hu.2

theorem sum_card_erase (F : ℝ → ℝ) (A : Finset V) :
    ∑ v, F (A.erase v).card = A.card * F (A.card - 1) + (Fintype.card V - A.card) * F A.card := by
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · rw [Finset.sum_congr rfl fun v hv => by
      rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.2 ⟨v, hv⟩), Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl fun v hv => by
      rw [Finset.erase_eq_of_notMem (Finset.mem_compl.1 hv)], Finset.sum_const, nsmul_eq_mul,
      Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]

/-- Second moment bound: `1 - E (U - m)² / s²` is a lower bound for `P (U ≥ T)`. -/
theorem survive_lower [Nonempty V] {T m s : ℝ} (hs : 0 < s) (hT : T ≤ m - s) (k : ℕ) :
    ∀ A : Finset V, 1 - ((1 - 2 / (Fintype.card V : ℝ)) ^ k * (A.card * (A.card - 1)) +
      (1 - 1 / (Fintype.card V : ℝ)) ^ k * (A.card * (1 - 2 * m)) + m ^ 2) / s ^ 2 ≤
        survive T k A := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero =>
    intro A
    have e : (1 - 2 / (Fintype.card V : ℝ)) ^ 0 * (A.card * (A.card - 1)) +
        (1 - 1 / (Fintype.card V : ℝ)) ^ 0 * (A.card * (1 - 2 * m)) + m ^ 2 =
        ((A.card : ℝ) - m) ^ 2 := by ring
    rw [e, survive]
    split_ifs with h
    · have : 0 ≤ ((A.card : ℝ) - m) ^ 2 / s ^ 2 := by positivity
      linarith
    · push Not at h
      have : 1 ≤ ((A.card : ℝ) - m) ^ 2 / s ^ 2 := by
        rw [one_le_div (by positivity)]
        nlinarith
      linarith
  | succ k ih =>
    intro A
    rw [survive, le_div_iff₀ hn0]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => ih (A.erase v))
    rw [sum_card_erase (fun x : ℝ => 1 - ((1 - 2 / (Fintype.card V : ℝ)) ^ k * (x * (x - 1)) +
      (1 - 1 / (Fintype.card V : ℝ)) ^ k * (x * (1 - 2 * m)) + m ^ 2) / s ^ 2) A]
    rw [pow_succ, pow_succ]
    generalize (1 - 2 / (Fintype.card V : ℝ)) ^ k = α
    generalize (1 - 1 / (Fintype.card V : ℝ)) ^ k = β
    field_simp
    ring

/-- The bound at the mean: if `U` starts from `x` elements and `m = x (1 - 1/n)^k`, then
`P (U ≥ m/2) ≥ 1 - 4/m`. -/
theorem survive_half {T : ℝ} (hV : 2 ≤ Fintype.card V) (A : Finset V) (k : ℕ)
    (hT : T = (1 - 1 / (Fintype.card V : ℝ)) ^ k * A.card / 2) (hT0 : 0 < T) :
    1 - 2 / T ≤ survive T k A := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  refine le_trans ?_ (survive_lower (m := 2 * T) (s := T) hT0 (by linarith) k A)
  set q := 1 - 1 / (Fintype.card V : ℝ) with hq
  set x : ℝ := (A.card : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hm : q ^ k * x = 2 * T := by rw [hT]; ring
  have h2 : 0 ≤ 1 - 2 / (Fintype.card V : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]; exact hn
  have h3 : 1 - 2 / (Fintype.card V : ℝ) ≤ q ^ 2 := by
    have : q ^ 2 = 1 - 2 / (Fintype.card V : ℝ) + (1 / (Fintype.card V : ℝ)) ^ 2 := by
      rw [hq]; ring
    rw [this]; linarith [sq_nonneg (1 / (Fintype.card V : ℝ))]
  clear_value q x
  have h4 : (1 - 2 / (Fintype.card V : ℝ)) ^ k * (x * (x - 1)) ≤ (2 * T) ^ 2 := by
    have h5 := pow_le_pow_left₀ h2 h3 k
    have h6 := pow_nonneg h2 k
    calc (1 - 2 / (Fintype.card V : ℝ)) ^ k * (x * (x - 1))
        ≤ (1 - 2 / (Fintype.card V : ℝ)) ^ k * (x * x) :=
          mul_le_mul_of_nonneg_left (by nlinarith) h6
      _ ≤ (q ^ 2) ^ k * (x * x) := mul_le_mul_of_nonneg_right h5 (mul_self_nonneg x)
      _ = (q ^ k * x) ^ 2 := by ring
      _ = _ := by rw [hm]
  have h7 : q ^ k * (x * (1 - 2 * (2 * T))) = 2 * T * (1 - 4 * T) := by
    rw [← mul_assoc, hm]; ring
  rw [h7]
  have h8 : ((1 - 2 / (Fintype.card V : ℝ)) ^ k * (x * (x - 1)) + 2 * T * (1 - 4 * T) +
      (2 * T) ^ 2) / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith
  linarith

end CriticalMixing
