import CriticalMixing.Core.Entropy
import CriticalMixing.Shared.Compare

/-!
# Scalar bounds for the Bernoulli relative entropy
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper

open CriticalMixing.Shared

theorem bernKL_self (p : ℝ) : bernKL p p = 0 := by
  unfold bernKL
  by_cases h0 : p = 0
  · simp [h0]
  by_cases h1 : 1 - p = 0
  · simp [h1, div_self h0]
  · simp [div_self h0, div_self h1]

theorem mul_log_div_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    a - b ≤ a * Real.log (a / b) := by
  have := kl_term_lower ha hb h
  nlinarith [sq_nonneg (√a - √b)]

/-- The Poisson divergence is at most the Bernoulli one. -/
theorem poisson_le_bernKL {q p : ℝ} (hq1 : q ≤ 1) (hp1 : p ≤ 1) (h1 : p = 1 → q = 1) :
    q * Real.log (q / p) - q + p ≤ bernKL q p := by
  have := mul_log_div_ge (a := 1 - q) (b := 1 - p) (by linarith) (by linarith)
    (fun h => by have := h1 (by linarith); linarith)
  unfold bernKL
  linarith

/-- The squared Hellinger distance bounds the divergence from below. -/
theorem sqrt_sub_sq_le_bernKL {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) : (√q - √p) ^ 2 ≤ bernKL q p := by
  have e1 := kl_term_lower hq0 hp0 h0
  have e2 := kl_term_lower (p := 1 - q) (q := 1 - p) (by linarith) (by linarith)
    (fun h => by have := h1 (by linarith); linarith)
  unfold bernKL
  nlinarith [sq_nonneg (√(1 - q) - √(1 - p))]

theorem bernKL_nonneg {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) : 0 ≤ bernKL q p :=
  (sq_nonneg _).trans (sqrt_sub_sq_le_bernKL hq0 hq1 hp0 hp1 h0 h1)

/-- The quadratic lower bound: `(q - p)² ≤ 4 M D(q ‖ p)` when both means are at most `M`. -/
theorem sq_sub_le_bernKL {q p M : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) (hqM : q ≤ M) (hpM : p ≤ M) :
    (q - p) ^ 2 ≤ 4 * M * bernKL q p := by
  have h := sqrt_sub_sq_le_bernKL hq0 hq1 hp0 hp1 h0 h1
  have e1 := Real.sq_sqrt hq0
  have e2 := Real.sq_sqrt hp0
  have hs : (√q + √p) ^ 2 ≤ 4 * M := by nlinarith [sq_nonneg (√q - √p)]
  have hM : 0 ≤ M := hq0.trans hqM
  calc (q - p) ^ 2 = (√q + √p) ^ 2 * (√q - √p) ^ 2 := by
        rw [← mul_pow]; congr 1; linear_combination -e1 + e2
    _ ≤ 4 * M * bernKL q p := mul_le_mul hs h (sq_nonneg _) (by linarith)

/-- The chi-square upper bound. -/
theorem bernKL_le_chi {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    bernKL q p ≤ (q - p) ^ 2 / (p * (1 - p)) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 < b → a * Real.log (a / b) ≤ a * (a / b - 1) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) ha.le
  have h1 := key q p hq0 hp0
  have hp' : 0 < 1 - p := by linarith
  have h2 := key (1 - q) (1 - p) (by linarith) hp'
  have e : (q - p) ^ 2 / (p * (1 - p)) =
      q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) := by
    field_simp; ring
  rw [e]; unfold bernKL; linarith

/-- Above the reference mean only the first term of the divergence is positive. -/
theorem bernKL_le_mul_log {q p : ℝ} (hq1 : q ≤ 1) (hp1 : p < 1) (hpq : p ≤ q) :
    bernKL q p ≤ q * Real.log (q / p) := by
  have h : Real.log ((1 - q) / (1 - p)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
  unfold bernKL
  nlinarith [mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 h)]

/-- The variational inequality for one occupation variable. -/
theorem bernKL_ge_tilt {q p s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h0 : p = 0 → q = 0) (h1 : p = 1 → q = 1) :
    q * s - p * (Real.exp s - 1) ≤ bernKL q p := by
  have e1 := mul_log_div_ge (a := q) (b := p * Real.exp s) hq0 (by positivity)
    (fun h => h0 (by simpa [Real.exp_ne_zero] using h))
  have e2 := mul_log_div_ge (a := 1 - q) (b := 1 - p) (by linarith) (by linarith)
    (fun h => by have := h1 (by linarith); linarith)
  have e3 : q * Real.log (q / (p * Real.exp s)) = q * Real.log (q / p) - q * s := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    have hp : p ≠ 0 := fun h => hq (h0 h)
    rw [← div_div, Real.log_div (div_ne_zero hq hp) (Real.exp_ne_zero _), Real.log_exp]; ring
  rw [e3] at e1
  unfold bernKL
  linarith

/-- If `q` is much larger than `l`, and `l` is comparable to `p`, the divergence is of order
`q log (q / l)`, and so is the difference. -/
theorem large_bound {q p l c : ℝ} (hq1 : q ≤ 1) (hp1 : p < 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hp : 0 < p) (hl : 0 < l) (hpl : c * l ≤ p) (hpl' : p ≤ l) (hq : Real.exp 2 * l ≤ q) :
    bernKL q p + |q - p| ≤
      (4 + Real.log (1 / c)) * (q * Real.log (q / l) - l * (Real.exp (Real.log (q / l)) - 1)) ∧
      0 ≤ Real.log (q / l) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h2 : 2 ≤ Real.log (q / l) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hl]; exact hq
  have hlq : l ≤ q := by
    nlinarith [Real.add_one_le_exp (2 : ℝ)]
  refine ⟨?_, by linarith⟩
  have e1 : q * Real.log (q / l) - l * (Real.exp (Real.log (q / l)) - 1) =
      q * Real.log (q / l) - q + l := by
    rw [Real.exp_log (by positivity)]; field_simp; ring
  rw [e1]
  have h3 := bernKL_le_mul_log hq1 hp1 (hpl'.trans hlq)
  have h4 : Real.log (q / p) ≤ Real.log (q / l) + Real.log (1 / c) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hp (by positivity)]
    nlinarith
  have h5 : |q - p| ≤ q := by rw [abs_le]; constructor <;> linarith
  have h6 : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have h7 := mul_le_mul_of_nonneg_left h4 hq0.le
  have h8 := mul_le_mul_of_nonneg_left h2 hq0.le
  have h9 : q ≤ 2 * (q * Real.log (q / l) - q + l) - q * Real.log (q / l) + q := by nlinarith
  nlinarith [mul_nonneg h6 hl.le, mul_le_mul_of_nonneg_left h8 h6]

end CriticalMixing.HardCoreUpper
