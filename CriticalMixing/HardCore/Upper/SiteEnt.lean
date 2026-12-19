import CriticalMixing.HardCore.Upper.Basic

/-!
# The entropy removed by one update

`siteEnt w p i = ∑_X p X (log (p X / w X) - log (P X / W X))`, where `P` and `W` sum over the two values
at the site `i`. The formula does not change when `w` is rescaled, and the log-sum inequality shows that
it is nonnegative.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; linarith
  · have hy' : 0 < y := hy.lt_of_ne fun e => h0.ne' (h e.symm)
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy' h0)) h0.le
    have h2 : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
    have h3 : x * (y / x) = y := by field_simp
    rw [mul_sub, h3, mul_one] at h1
    rw [h2, mul_neg]
    linarith

/-- The log-sum inequality with weights. -/
theorem log_sum {J : Type*} (s : Finset J) (w x y : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hx : ∀ j ∈ s, 0 ≤ x j) (hy : ∀ j ∈ s, 0 ≤ y j) (h : ∀ j ∈ s, y j = 0 → x j = 0) :
    (∑ j ∈ s, w j * x j) * Real.log ((∑ j ∈ s, w j * x j) / ∑ j ∈ s, w j * y j) ≤
      ∑ j ∈ s, w j * (x j * Real.log (x j / y j)) := by
  set A := ∑ j ∈ s, w j * x j with hA
  set B := ∑ j ∈ s, w j * y j with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hx j hj)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hy j hj)
  rcases hA0.eq_or_lt with h0 | h0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      fun j hj => mul_nonneg (hw j hj) (hx j hj)).1 h0.symm
    rw [← h0, zero_mul]
    refine (Finset.sum_eq_zero fun j hj => ?_).ge
    rw [← mul_assoc, hz j hj, zero_mul]
  · have hBpos : 0 < B := by
      refine hB0.lt_of_ne fun e => h0.ne' ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        fun j hj => mul_nonneg (hw j hj) (hy j hj)).1 e.symm
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases mul_eq_zero.1 (hz j hj) with h1 | h1
      · rw [h1, zero_mul]
      · rw [h j hj h1, mul_zero]
    set c := A / B
    have hc : 0 < c := div_pos h0 hBpos
    have hterm : ∀ j ∈ s, w j * (x j * Real.log c + x j - c * y j) ≤
        w j * (x j * Real.log (x j / y j)) := by
      intro j hj
      refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
      rcases (hx j hj).eq_or_lt with h1 | h1
      · rw [← h1]
        have := mul_nonneg hc.le (hy j hj)
        linarith
      · have hyj : 0 < y j := (hy j hj).lt_of_ne fun e => h1.ne' (h j hj e.symm)
        have h2 := sub_le_mul_log_div h1.le (mul_pos hc hyj).le
          fun e => absurd e (mul_pos hc hyj).ne'
        have e : x j / (c * y j) = x j / y j / c := by field_simp
        rw [e, Real.log_div (div_pos h1 hyj).ne' hc.ne', mul_sub] at h2
        linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hterm)
    have e : ∀ j, w j * (x j * Real.log c + x j - c * y j) =
        w j * x j * Real.log c + w j * x j - c * (w j * y j) := fun j => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hA, ← hB]
    have : c * B = A := div_mul_cancel₀ A hBpos.ne'
    linarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The sum of `p` over the two values at the site `i`. -/
def pairS (p : (V → Bool) → ℝ) (i : V) (X : V → Bool) : ℝ := ∑ b, p (Function.update X i b)

theorem pairS_update (p : (V → Bool) → ℝ) (i : V) (X : V → Bool) (b : Bool) :
    pairS p i (Function.update X i b) = pairS p i X := by simp [pairS]

theorem pairS_nonneg {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (i : V) (X : V → Bool) :
    0 ≤ pairS p i X := Finset.sum_nonneg fun _ _ => hp _

theorem le_pairS {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (i : V) (X : V → Bool) :
    p X ≤ pairS p i X := by
  have h := Finset.single_le_sum (f := fun b => p (Function.update X i b)) (fun b _ => hp _)
    (Finset.mem_univ (X i))
  simpa [pairS] using h

/-- Each configuration is counted twice by the pair sums. -/
theorem sum_pairS_mul (i : V) (g h : (V → Bool) → ℝ)
    (hh : ∀ X b, h (Function.update X i b) = h X) :
    ∑ X, pairS g i X * h X = 2 * ∑ X, g X * h X := by
  let φ : (V → Bool) × Bool → (V → Bool) × Bool := fun a => (Function.update a.1 i a.2, a.1 i)
  have hφ : Function.Involutive φ := fun a => by simp [φ]
  calc ∑ X, pairS g i X * h X
      = ∑ a : (V → Bool) × Bool, g (φ a).1 * h (φ a).1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [pairS, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by simp only [φ, hh]
    _ = ∑ a : (V → Bool) × Bool, g a.1 * h a.1 :=
        Fintype.sum_equiv hφ.toPerm _ _ fun _ => rfl
    _ = 2 * ∑ X, g X * h X := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
          ← Finset.mul_sum]
        norm_num

/-- The entropy of one update for rescaled weights. -/
theorem siteEnt_scaled {w p : (V → Bool) → ℝ} (hw : ∀ X, 0 ≤ w X) (hp : ∀ X, 0 ≤ p X)
    (h : ∀ X, w X = 0 → p X = 0) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (i : V) :
    c * siteEnt (fun X => w X / c') (fun X => p X / c) i =
      ∑ X, p X * (Real.log (p X / w X) - Real.log (pairS p i X / pairS w i X)) := by
  rw [siteEnt, kl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rcases (hp X).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have hwX : 0 < w X := (hw X).lt_of_ne fun e => h0.ne' (h X e.symm)
    have hP : 0 < pairS p i X := h0.trans_le (le_pairS hp i X)
    have hW : 0 < pairS w i X := hwX.trans_le (le_pairS hw i X)
    have e : p X / c / upd (fun X => w X / c') i (fun X => p X / c) X =
        p X / w X / (pairS p i X / pairS w i X) := by
      simp only [upd, ← Finset.sum_div]
      change p X / c / (pairS p i X / c * (w X / c' / (pairS w i X / c'))) = _
      field_simp
    rw [e, Real.log_div (by positivity) (by positivity)]
    field_simp

theorem siteEnt_eq {w p : (V → Bool) → ℝ} (hw : ∀ X, 0 ≤ w X) (hp : ∀ X, 0 ≤ p X)
    (h : ∀ X, w X = 0 → p X = 0) (i : V) :
    siteEnt w p i =
      ∑ X, p X * (Real.log (p X / w X) - Real.log (pairS p i X / pairS w i X)) := by
  simpa using siteEnt_scaled hw hp h one_pos one_pos i

theorem siteEnt_gibbs {w p : (V → Bool) → ℝ} (hw : ∀ X, 0 ≤ w X) (hp : ∀ X, 0 ≤ p X)
    (h : ∀ X, w X = 0 → p X = 0) (hZ : 0 < ∑ X, w X) (i : V) :
    siteEnt (gibbs w) p i = siteEnt w p i := by
  have h1 := siteEnt_scaled hw hp h one_pos hZ i
  rw [siteEnt_eq hw hp h, ← h1, one_mul]
  simp only [div_one]
  rfl

theorem siteEnt_nonneg {w p : (V → Bool) → ℝ} (hw : ∀ X, 0 ≤ w X) (hp : ∀ X, 0 ≤ p X)
    (h : ∀ X, w X = 0 → p X = 0) (i : V) : 0 ≤ siteEnt w p i := by
  have e1 := sum_pairS_mul i (fun X => p X * Real.log (p X / w X)) (fun _ => 1) fun _ _ => rfl
  have e2 := sum_pairS_mul i p (fun X => Real.log (pairS p i X / pairS w i X))
    fun X b => by simp only [pairS_update]
  have h3 : ∑ X, pairS p i X * Real.log (pairS p i X / pairS w i X) ≤
      ∑ X, pairS (fun X => p X * Real.log (p X / w X)) i X * 1 := by
    refine Finset.sum_le_sum fun X _ => ?_
    have := log_sum univ (fun _ : Bool => 1) (fun b => p (Function.update X i b))
      (fun b => w (Function.update X i b)) (fun _ _ => zero_le_one) (fun _ _ => hp _)
      (fun _ _ => hw _) fun _ _ => h _
    simpa only [one_mul, mul_one, pairS] using this
  rw [siteEnt_eq hw hp h]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one] at e1 ⊢
  simp only [mul_one] at h3
  linarith

end CriticalMixing.HardCoreUpper.Records
