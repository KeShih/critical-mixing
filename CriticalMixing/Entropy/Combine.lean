import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Combining linear and nonlinear lower bounds on entropy dissipation -/

noncomputable section
namespace CriticalMixing

theorem combine_dissipation {a b H N A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H) (hN : 0 < N)
    (h1 : a * H / √N ≤ A) (h2 : b * H * min 1 √(H / N) ≤ A) :
    min a b / 2 * H * min 1 √((1 + H) / N) ≤ A := by
  have hx : min 1 √((1 + H) / N) ≤ 1 / √N + min 1 √(H / N) := by
    rcases le_total 1 √(H / N) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))
    rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    rw [add_div]
    rw [show (1 : ℝ) / √N = √(1 / N) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity : 0 ≤ 1 / N),
      Real.sq_sqrt (by positivity : 0 ≤ H / N)]
    linarith [mul_nonneg (Real.sqrt_nonneg (1 / N)) (Real.sqrt_nonneg (H / N))]
  have hp := lt_min ha hb
  have hc := mul_le_mul_of_nonneg_left hx (mul_nonneg hp.le hH)
  have hf : min a b * H * (1 / √N) ≤ A := by
    rw [← mul_div_assoc, mul_one]
    exact le_trans (by gcongr; exact min_le_left _ _) h1
  have hg : min a b * H * min 1 √(H / N) ≤ A := by
    exact le_trans (by gcongr; exact min_le_right _ _) h2
  linarith

end CriticalMixing
