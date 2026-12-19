import CriticalMixing.HardCore.Upper.Rounds.Exchange
import CriticalMixing.HardCore.Upper.Rounds.Facts
import CriticalMixing.HardCore.Upper.Rounds.Deficit

/-!
# Costly queries, and the scalar inequalities of Proposition 7.4

A query is costly at a record `Y` if the failure event has conditional probability more than `√t`.
Part (ii) of Proposition 7.1 then forces a deficit of occupation, in the form (7.7).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Scalars -/

theorem chi_nonneg {q p : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p < 1) :
    0 ≤ berKL q p := by
  have h1 : q - p ≤ q * Real.log (q / p) := by
    rcases q0.eq_or_lt with h | h
    · rw [← h]; simp [p0.le]
    · have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos h p0)) q0
      rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
  have h2 : (1 - q) - (1 - p) ≤ (1 - q) * Real.log ((1 - q) / (1 - p)) := by
    rcases (sub_nonneg.2 q1).eq_or_lt with h | h
    · rw [← h]; simp [p1.le]
    · have := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos h (sub_pos.2 p1))) h.le
      rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
  unfold berKL Shared.bernKL
  linarith

/-- The divergence of two Bernoulli laws is at most the chi-square distance. -/
theorem chi_le {q p : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p < 1) :
    berKL q p ≤ (q - p) ^ 2 / (p * (1 - p)) := by
  have h1 : q * Real.log (q / p) ≤ q * (q / p - 1) := by
    rcases q0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h p0)) q0
  have hp : 0 < 1 - p := sub_pos.2 p1
  have h2 : (1 - q) * Real.log ((1 - q) / (1 - p)) ≤ (1 - q) * ((1 - q) / (1 - p) - 1) := by
    rcases (sub_nonneg.2 q1).eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hp)) h.le
  have e : (q - p) ^ 2 / (p * (1 - p)) = q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) := by
    field_simp; ring
  rw [e]
  exact add_le_add h1 h2

/-- The critical activity is at most a constant over `d`, read off from one isolated vertex. -/
theorem lamC_le_of (hM : MarginalBounds) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → lamC d ≤ C / d := by
  obtain ⟨c, C, hcp, hC, hM⟩ := hM
  refine ⟨C / c, by positivity, fun d hd => ?_⟩
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ lamC d := div_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hS : Sys (⊥ : SimpleGraph Unit) d (fun _ => lamC d) (Real.exp 1) :=
    ⟨hd, fun v => by simp, fun _ => h0, fun _ =>
      le_mul_of_one_le_left h0 (Real.one_le_exp zero_le_one)⟩
  obtain ⟨h3, -, -, h4, -⟩ := hM Unit ⊥ d _ hS ()
  have h5 := h3.trans h4
  rw [div_div, mul_comm c, ← div_div, le_div_iff₀ hcp]
  linarith

/-- The split of one discrepancy into an `ℓ¹` part and three square parts, as in (7.9). -/
theorem split_sq {z a u s₁ s₂ L w : ℝ} (hw : 0 < w) (hz : z = a + (u + s₁ + s₂))
    (hzL : |z| ≤ L * w) :
    z ^ 2 / w ≤ 2 * L * |a| + 3 * (u ^ 2 / w + s₁ ^ 2 / w + s₂ ^ 2 / w) := by
  have h1 : z * a ≤ L * w * |a| :=
    (le_abs_self _).trans ((abs_mul z a).trans_le (mul_le_mul_of_nonneg_right hzL (abs_nonneg a)))
  have h2 : z * (u + s₁ + s₂) ≤ z ^ 2 / 2 + (u + s₁ + s₂) ^ 2 / 2 := by
    linarith [sq_nonneg (z - (u + s₁ + s₂))]
  have h3 : (u + s₁ + s₂) ^ 2 ≤ 3 * (u ^ 2 + s₁ ^ 2 + s₂ ^ 2) := by
    linarith [sq_nonneg (u - s₁), sq_nonneg (u - s₂), sq_nonneg (s₁ - s₂)]
  have h4 : z ^ 2 = z * a + z * (u + s₁ + s₂) := by
    nth_rewrite 1 [pow_two]; nth_rewrite 2 [hz]; ring
  have h5 : z ^ 2 ≤ (2 * L * |a|) * w + 3 * (u ^ 2 + s₁ ^ 2 + s₂ ^ 2) := by linarith
  rw [div_le_iff₀ hw]
  refine h5.trans (le_of_eq ?_)
  field_simp

/-! ## Costly queries -/

/-- Switching off the known occupied sites does not change a deficit with free coefficients. -/
theorem sum_freeLaw (Y : Rec V) (p : (V → Bool) → ℝ) (F : (V → Bool) → ℝ)
    (hF : ∀ X, F (fun v => X v && decide (v ∉ Y.O ∪ Y.R)) = F X) :
    ∑ X, freeLaw Y p X * F X = ∑ X, p X * F X := by
  simp only [freeLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (fun v => X v && decide (v ∉ Y.O ∪ Y.R))]
  · rw [ite_eq_left rfl, hF]
  · intro τ _ hτ; rw [ite_eq_right (Ne.symm hτ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem act_known {G : SimpleGraph V} {lam : V → ℝ} {r : ℝ} {X : V → Bool} {S E : Finset V} {v : V}
    (h : v ∈ (obs X S E).O ∪ (obs X S E).R) : act G lam r (obs X S E) v = 0 := by
  unfold act
  rw [ite_eq_left]
  rcases Finset.mem_union.1 h with h | h
  · exact Or.inl (Finset.mem_filter.1 h).1
  · exact Or.inr (Or.inl h)

theorem UQ_free {M : ℕ} (t : ℝ) (p : V → ℝ) (ρ : Fin M → ℝ) {c : Fin M → V → ℝ} {A : Finset V}
    (hA : ∀ k, ∀ v ∈ A, c k v = 0) (X : V → Bool) :
    UQ t p ρ c (fun v => X v && decide (v ∉ A)) = UQ t p ρ c X := by
  unfold UQ
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 3
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ A
  · rw [hA k z hz, zero_mul, zero_mul]
  · simp [hz]

/-- **The deficit at a costly query (7.7).** `hfail` is part (ii) of Proposition 7.1 at the record `Y`. -/
theorem deficit_of_costly {ν : (V → Bool) → ℝ} (hν : IsLaw ν) {t r θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {Y : Rec V} (hY : Good ν Y) (Vf : Rec V → Finset V → Prop)
    (U : (V → Bool) → ℝ) (hU : ∀ X, 0 ≤ U X)
    (hfail : ∀ X, post ν r Y X ≠ 0 → U X ≤ del t ^ 2 →
      avg θ (Y.S)ᶜ (fun B => if Vf (Y.add X B) B then 1 else 0) ≤ √t / 2)
    (hcost : √t < fresh ν r θ Y fun X B => if Vf (Y.add X B) B then 1 else 0) :
    del t ^ 2 * √t / 2 ≤ ∑ X, post ν r Y X * U X := by
  have hp := post_isLaw (r := r) hν.nonneg hY
  have h1 : ∀ X, post ν r Y X * avg θ (Y.S)ᶜ (fun B => if Vf (Y.add X B) B then 1 else 0) ≤
      post ν r Y X * (√t / 2) + post ν r Y X * (if del t ^ 2 < U X then 1 else 0) := by
    intro X
    by_cases h0 : post ν r Y X = 0
    · simp [h0]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg X)
    by_cases hX : del t ^ 2 < U X
    · rw [ite_eq_left hX]
      have h2 : avg θ (Y.S)ᶜ (fun B => if Vf (Y.add X B) B then (1 : ℝ) else 0) ≤ 1 :=
        (avg_mono hθ0 hθ1 (g := fun _ => 1) fun B _ => by split_ifs <;> norm_num).trans
          (avg_const θ 1 _).le
      linarith [Real.sqrt_nonneg t]
    · rw [ite_eq_right hX, add_zero]
      exact hfail X h0 (not_lt.1 hX)
  have h3 := Finset.sum_le_sum fun X (_ : X ∈ univ) => h1 X
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, ← fresh_eq] at h3
  have h4 : del t ^ 2 * ∑ X, post ν r Y X * (if del t ^ 2 < U X then 1 else 0) ≤
      ∑ X, post ν r Y X * U X := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg X)
    split_ifs with h
    · rw [mul_one]; exact h.le
    · rw [mul_zero]; exact hU X
  have h5 : √t / 2 ≤ ∑ X, post ν r Y X * (if del t ^ 2 < U X then 1 else 0) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (del t))
  linarith

end CriticalMixing.HardCoreUpper.Rounds
