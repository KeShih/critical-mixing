import CriticalMixing.HardCore.Upper.Entropy.Comparison
import CriticalMixing.HardCore.Upper.Entropy.PinChain

/-!
# The one-site cost in terms of the conditional probabilities

If `c` gives the conditional probabilities of `w` at `i` and `c ≤ M`, then
`locDist ξ i c ≤ √(8 M A_i) + 8 A_i` and `A_i ≥ q_i s - M (e^s - 1)` for `s ≥ 0`.
The last section solves `y = a + T y` for a nonnegative matrix with small column sums.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A distance between two probabilities, in terms of the divergence and a bound for the second. -/
theorem abs_sub_le_bernKL {q p M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) (hpM : p ≤ M) :
    |q - p| ≤ √(8 * M * berKL q p) + 8 * berKL q p := by
  have hD : 0 ≤ berKL q p := bernKL_nonneg hq0 hq1 hp0 hp1 h0 h1
  have hs := Real.sqrt_nonneg (8 * M * berKL q p)
  rcases le_or_gt q (2 * p) with h | h
  · have h2 : (q - p) ^ 2 ≤ 4 * (2 * p) * berKL q p :=
      sq_sub_le_bernKL hq0 hq1 hp0 hp1 h0 h1 h (by linarith)
    have h3 : (q - p) ^ 2 ≤ 8 * M * berKL q p :=
      h2.trans (by nlinarith [mul_le_mul_of_nonneg_right hpM hD])
    linarith [Real.abs_le_sqrt h3]
  · have h2 : (q - p) ^ 2 ≤ 4 * q * berKL q p :=
      sq_sub_le_bernKL hq0 hq1 hp0 hp1 h0 h1 le_rfl (by linarith)
    have hpos : 0 < q - p := by linarith
    have h3 : (q - p) * (q - p) ≤ (q - p) * (8 * berKL q p) := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : q ≤ 2 * (q - p)) hD]
    rw [abs_of_pos hpos]
    linarith [le_of_mul_le_mul_left h3 hpos]

/-- The cost of the pair of configurations that differ at `i`. -/
def loc (ξ : (V → Bool) → ℝ) (i : V) (c : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  (ξ (update σ i true) + ξ (update σ i false)) *
    berKL (ξ (update σ i true) / (ξ (update σ i true) + ξ (update σ i false))) (c σ)

section Pair

variable {w ξ : (V → Bool) → ℝ} {i : V} {c : (V → Bool) → ℝ}

/-- The conditional probability under `ξ` vanishes or equals one together with the rule. -/
theorem pair_ac (hw : ∀ σ, 0 ≤ w σ) (hξ : SuppLaw w ξ) (h : Cond w i c) (σ : V → Bool)
    (hm : 0 < ξ (update σ i true) + ξ (update σ i false)) :
    (c σ = 0 → ξ (update σ i true) = 0) ∧ (c σ = 1 → ξ (update σ i false) = 0) ∧
      0 < w (update σ i true) + w (update σ i false) := by
  have h1 := h σ
  have a1 := hw (update σ i true)
  have a0 := hw (update σ i false)
  refine ⟨fun hc => hξ.supp _ ?_, fun hc => hξ.supp _ ?_, ?_⟩
  · rw [hc, zero_mul] at h1; exact h1
  · rw [hc, one_mul] at h1; linarith
  · refine (add_nonneg a1 a0).lt_of_ne fun h0 => ?_
    have b1 := hξ.supp (update σ i true) (by linarith)
    have b0 := hξ.supp (update σ i false) (by linarith)
    rw [b1, b0] at hm; simp at hm

theorem siteEnt_eq_loc (hw : ∀ σ, 0 ≤ w σ) (hξ : SuppLaw w ξ) (h : Cond w i c) :
    2 * siteEnt w ξ i = ∑ σ, loc ξ i c σ := by
  rw [siteEnt, kl, ← sum_pair i]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have n1 := hξ.nonneg (update σ i true)
  have n0 := hξ.nonneg (update σ i false)
  rcases (add_nonneg n1 n0).eq_or_lt with hm | hm
  · have b1 : ξ (update σ i true) = 0 := by linarith
    have b0 : ξ (update σ i false) = 0 := by linarith
    simp [loc, b1, b0]
  · obtain ⟨_, _, hW⟩ := pair_ac hw hξ h σ hm
    have hc := h σ
    have e : ∀ b, upd w i ξ (update σ i b) = (ξ (update σ i true) + ξ (update σ i false)) *
        (w (update σ i b) / (w (update σ i true) + w (update σ i false))) := fun b => by
      simp only [upd, update_idem, Fintype.sum_bool]
    have e1 : w (update σ i true) / (w (update σ i true) + w (update σ i false)) = c σ := by
      rw [div_eq_iff hW.ne']; exact hc
    have e0 : w (update σ i false) / (w (update σ i true) + w (update σ i false)) = 1 - c σ := by
      rw [div_eq_iff hW.ne']; linarith
    rw [e, e, e1, e0]
    unfold loc berKL Shared.bernKL
    set m := ξ (update σ i true) + ξ (update σ i false) with hmd
    have e2 : 1 - ξ (update σ i true) / m = ξ (update σ i false) / m := by
      rw [eq_div_iff hm.ne', sub_mul, div_mul_cancel₀ _ hm.ne']; linarith
    rw [e2, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne',
      div_div, div_div]

theorem sum_pair_mass (hξ : IsLaw ξ) :
    ∑ σ, (ξ (update σ i true) + ξ (update σ i false)) = 2 := by
  rw [sum_pair, hξ.sum_eq_one, mul_one]

/-- The facts on one pair used below. -/
theorem pair_facts (hw : ∀ σ, 0 ≤ w σ) (hξ : SuppLaw w ξ) (h : Cond w i c)
    (h0 : ∀ σ, 0 ≤ c σ) (h1 : ∀ σ, c σ ≤ 1) {M : ℝ} (hM : ∀ σ, c σ ≤ M) (σ : V → Bool) :
    0 ≤ loc ξ i c σ ∧
    |ξ (update σ i true) - c σ * (ξ (update σ i true) + ξ (update σ i false))| ≤
      √(ξ (update σ i true) + ξ (update σ i false)) * √(8 * M * loc ξ i c σ) + 8 * loc ξ i c σ ∧
    ∀ s, 0 ≤ s → ξ (update σ i true) * s -
      M * (Real.exp s - 1) * (ξ (update σ i true) + ξ (update σ i false)) ≤ loc ξ i c σ := by
  have n1 := hξ.nonneg (update σ i true)
  have n0 := hξ.nonneg (update σ i false)
  have hc0 := h0 σ
  have hc1 := h1 σ
  rcases (add_nonneg n1 n0).eq_or_lt with hm | hm
  · have b1 : ξ (update σ i true) = 0 := by linarith
    have b0 : ξ (update σ i false) = 0 := by linarith
    simp [loc, b1, b0]
  · obtain ⟨z0, z1, _⟩ := pair_ac hw hξ h σ hm
    unfold loc
    set x := ξ (update σ i true)
    set m := x + ξ (update σ i false) with hmd
    have hx : x = m * (x / m) := by field_simp
    have u0 : 0 ≤ x / m := by positivity
    have u1 : x / m ≤ 1 := by rw [div_le_one hm]; linarith
    have a0 : c σ = 0 → x / m = 0 := fun hc => by rw [z0 hc, zero_div]
    have a1 : c σ = 1 → x / m = 1 := fun hc => by
      rw [div_eq_one_iff_eq hm.ne']; linarith [z1 hc]
    have hD : 0 ≤ berKL (x / m) (c σ) := bernKL_nonneg u0 u1 hc0 hc1 a0 a1
    refine ⟨mul_nonneg hm.le hD, ?_, fun s hs => ?_⟩
    · have k := abs_sub_le_bernKL u0 u1 hc0 hc1 a0 a1 (hM σ)
      have e1 : x - c σ * m = m * (x / m - c σ) := by rw [mul_sub, ← hx]; ring
      have e2 : √m * √(8 * M * (m * berKL (x / m) (c σ))) =
          m * √(8 * M * berKL (x / m) (c σ)) := by
        rw [← Real.sqrt_mul hm.le,
          show m * (8 * M * (m * berKL (x / m) (c σ))) =
            m ^ 2 * (8 * M * berKL (x / m) (c σ)) by ring,
          Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
      rw [e1, e2, abs_mul, abs_of_pos hm]
      nlinarith [mul_le_mul_of_nonneg_left k hm.le]
    · have k := bernKL_ge_tilt (s := s) u0 u1 hc0 hc1 a0 a1
      have hs1 : 0 ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
      have k1 := mul_le_mul_of_nonneg_left
        ((sub_le_sub_left (mul_le_mul_of_nonneg_right (hM σ) hs1) _).trans k) hm.le
      have e : m * (x / m * s - M * (Real.exp s - 1)) = x * s - M * (Real.exp s - 1) * m := by
        rw [mul_sub, ← mul_assoc, ← hx]; ring
      rw [e] at k1
      exact k1

theorem locDist_le (hw : ∀ σ, 0 ≤ w σ) (hξ : SuppLaw w ξ) (h : Cond w i c)
    (h0 : ∀ σ, 0 ≤ c σ) (h1 : ∀ σ, c σ ≤ 1) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ σ, c σ ≤ M) :
    locDist ξ i c ≤ √(8 * M * siteEnt w ξ i) + 8 * siteEnt w ξ i := by
  have hf := pair_facts hw hξ h h0 h1 hM
  have e := siteEnt_eq_loc hw hξ h
  have hn : ∀ σ, 0 ≤ ξ (update σ i true) + ξ (update σ i false) := fun σ =>
    add_nonneg (hξ.nonneg _) (hξ.nonneg _)
  have k1 : ∑ σ, √(ξ (update σ i true) + ξ (update σ i false)) * √(8 * M * loc ξ i c σ) ≤
      2 * √(8 * M * siteEnt w ξ i) := by
    refine (Real.sum_sqrt_mul_sqrt_le univ (fun σ => hn σ)
      fun σ => mul_nonneg (by positivity) (hf σ).1).trans (le_of_eq ?_)
    rw [sum_pair_mass hξ.toIsLaw, ← Finset.mul_sum, ← e, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * (8 * M * (2 * siteEnt w ξ i)) = 2 ^ 2 * (8 * M * siteEnt w ξ i) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have k2 := Finset.sum_le_sum fun σ (_ : σ ∈ univ) => (hf σ).2.1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← e] at k2
  rw [locDist]
  linarith

theorem le_siteEnt (hw : ∀ σ, 0 ≤ w σ) (hξ : SuppLaw w ξ) (h : Cond w i c)
    (h0 : ∀ σ, 0 ≤ c σ) (h1 : ∀ σ, c σ ≤ 1) {M : ℝ} (hM : ∀ σ, c σ ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    occ ξ i * s - M * (Real.exp s - 1) ≤ siteEnt w ξ i := by
  have e := siteEnt_eq_loc hw hξ h
  have k := Finset.sum_le_sum fun σ (_ : σ ∈ univ) => (pair_facts hw hξ h h0 h1 hM σ).2.2 s hs
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_pair_mass hξ.toIsLaw,
    ← e] at k
  have e2 : ∑ σ, ξ (update σ i true) = 2 * occ ξ i := by
    rw [occ_eq_sum, ← sum_pair i]
    exact Finset.sum_congr rfl fun σ _ => by simp
  rw [e2] at k
  linarith

end Pair

/-- A nonnegative solution of `y = a + T y` with a bound for its sum. -/
theorem exists_neumann {T : V → V → ℝ} (hT : ∀ i j, 0 ≤ T i j) (hcol : ∀ j, ∑ i, T i j ≤ 1 / 4)
    {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, y i = a i + ∑ j, T i j * y j) ∧
      ∑ i, y i ≤ 2 * ∑ i, a i := by
  let s : ℕ → V → ℝ := fun k => (fun x i => ∑ j, T i j * x j)^[k] a
  have hs : ∀ k i, s (k + 1) i = ∑ j, T i j * s k j := fun k i => by
    simp only [s, Function.iterate_succ_apply']
  have h0 : ∀ k i, 0 ≤ s k i := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih =>
      intro i; rw [hs]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hT i j) (ih j)
  have hA : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have h1 : ∀ k, ∑ i, s k i ≤ (∑ i, a i) * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      have e : ∑ i, s (k + 1) i = ∑ j, (∑ i, T i j) * s k j := by
        simp only [hs, Finset.sum_mul]; exact Finset.sum_comm
      have h2 : ∑ j, (∑ i, T i j) * s k j ≤ ∑ j, 1 / 4 * s k j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (h0 k j)
      have h3 : 0 ≤ ∑ j, s k j := Finset.sum_nonneg fun j _ => h0 k j
      rw [← Finset.mul_sum] at h2
      rw [e, pow_succ]; linarith
  have hg : Summable fun k : ℕ => (∑ i, a i) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : ∀ i, Summable fun k => s k i := fun i =>
    Summable.of_nonneg_of_le (fun k => h0 k i)
      (fun k => (Finset.single_le_sum (fun j _ => h0 k j) (mem_univ i)).trans (h1 k)) hg
  refine ⟨fun i => ∑' k, s k i, fun i => tsum_nonneg fun k => h0 k i, fun i => ?_, ?_⟩
  · have e1 : ∑' k, s k i = s 0 i + ∑' k, s (k + 1) i := (hsum i).tsum_eq_zero_add
    have e2 : ∑' k, s (k + 1) i = ∑ j, T i j * ∑' k, s k j := by
      simp only [hs]
      rw [Summable.tsum_finsetSum fun j _ => (hsum j).mul_left (T i j)]
      exact Finset.sum_congr rfl fun j _ => tsum_mul_left
    change ∑' k, s k i = a i + ∑ j, T i j * ∑' k, s k j
    rw [e1, e2]; rfl
  · change ∑ i, ∑' k, s k i ≤ _
    rw [← Summable.tsum_finsetSum fun i _ => hsum i]
    calc ∑' k, ∑ i, s k i ≤ ∑' k : ℕ, (∑ i, a i) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum h1 (summable_sum fun i _ => hsum i) hg
      _ = 2 * ∑ i, a i := by rw [tsum_mul_left, tsum_geometric_two]; ring

end CriticalMixing.HardCoreUpper
