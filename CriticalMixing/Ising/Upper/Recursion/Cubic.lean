import CriticalMixing.Ising.Upper.Recursion.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The cubic contraction of messages (Section 3.2)

Let `t = 1 / d` with `d ≥ 2` and let `D = d |artanh (t m) - artanh (t m')|` be the scaled difference of two
messages. Then `D + D ^ 3 / 16 ≤ |artanh m - artanh m'|`. With `z = D / 2` this is the paper's
`z + z ^ 3 / 4 ≤ |v - w| / 2`. The paper first moves the pair `v, w` to a centered one. Here both facts come from
one monotone function, `psi d m = artanh m - y - y ^ 3 / 4` with `y = d artanh (m / d)`.
-/

noncomputable section

open Finset

namespace CriticalMixing.IsingUpper

/-- `artanh x ^ 2 ≤ x ^ 2 / (1 - x ^ 2)`, from `y ≤ sinh y`. -/
theorem artanh_sq_le {x : ℝ} (hx : |x| < 1) : Real.artanh x ^ 2 ≤ x ^ 2 / (1 - x ^ 2) := by
  have h := abs_lt.1 hx
  have h1 := one_sub_sq_pos hx
  have h2 : |Real.artanh x| ≤ |Real.sinh (Real.artanh x)| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have h3 := sq_le_sq.2 h2
  rwa [Real.sinh_artanh ⟨h.1, h.2⟩, div_pow, Real.sq_sqrt h1.le] at h3

/-- The function behind the cubic contraction. -/
def psi (d m : ℝ) : ℝ :=
  Real.artanh m - d * Real.artanh (d⁻¹ * m) - (d * Real.artanh (d⁻¹ * m)) ^ 3 / 4

theorem abs_inv_mul_lt {d m : ℝ} (hd : 2 ≤ d) (hm : |m| < 1) : |d⁻¹ * m| < 1 := by
  have h1 : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h0 : 0 ≤ d⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg m) h1).trans_lt hm

theorem psi_monotoneOn {d : ℝ} (hd : 2 ≤ d) : MonotoneOn (psi d) (Set.Ioo (-1) 1) := by
  have hd0 : d ≠ 0 := by linarith
  have hder : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (psi d)
      (1 / (1 - m ^ 2) - (1 + 3 / 4 * (d * Real.artanh (d⁻¹ * m)) ^ 2) / (1 - (d⁻¹ * m) ^ 2)) m := by
    intro m hm
    have hm' : |m| < 1 := abs_lt.2 hm
    have h1 : HasDerivAt (fun m => d * Real.artanh (d⁻¹ * m)) (1 / (1 - (d⁻¹ * m) ^ 2)) m := by
      refine ((HasDerivAt.comp m (hasDerivAt_artanh (abs_inv_mul_lt hd hm'))
        ((hasDerivAt_id m).const_mul d⁻¹)).const_mul d).congr_deriv ?_
      field_simp
    refine (((hasDerivAt_artanh hm').sub h1).sub ((h1.pow 3).div_const 4)).congr_deriv ?_
    push_cast; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun m hm => (hder m hm).continuousAt.continuousWithinAt)
    (fun m hm => (hder m (interior_subset hm)).differentiableAt.differentiableWithinAt) fun m hm => ?_
  replace hm := interior_subset hm
  rw [(hder m hm).deriv, sub_nonneg]
  have hm' : |m| < 1 := abs_lt.2 hm
  have h1 := one_sub_sq_pos hm'
  have h2 := one_sub_sq_pos (abs_inv_mul_lt hd hm')
  have h3 := artanh_sq_le (abs_inv_mul_lt hd hm')
  rw [le_div_iff₀ h2] at h3
  set A := Real.artanh (d⁻¹ * m)
  have hdm : (d⁻¹ * m) ^ 2 * d ^ 2 = m ^ 2 := by field_simp
  set w := (d⁻¹ * m) ^ 2 with hw
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have hw0 : 0 ≤ w := sq_nonneg _
  have h4 : (d * A) ^ 2 * (1 - w) ≤ m ^ 2 := by
    calc (d * A) ^ 2 * (1 - w) = d ^ 2 * (A ^ 2 * (1 - w)) := by ring
      _ ≤ d ^ 2 * w := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = m ^ 2 := by rw [← hdm]; ring
  have h5 : w ≤ m ^ 2 / 4 := by nlinarith
  rw [div_le_div_iff₀ h2 h1, one_mul]
  have h6 : 0 ≤ (d * A) ^ 2 := sq_nonneg _
  have h7 : (d * A) ^ 2 * (1 - m ^ 2) ≤ m ^ 2 :=
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg m]) h6).trans h4
  nlinarith

/-- **The cubic contraction.** -/
theorem cubic_contraction {d m m' : ℝ} (hd : 2 ≤ d) (hm : |m| < 1) (hm' : |m'| < 1) :
    d * |Real.artanh (d⁻¹ * m) - Real.artanh (d⁻¹ * m')| +
      (d * |Real.artanh (d⁻¹ * m) - Real.artanh (d⁻¹ * m')|) ^ 3 / 16 ≤
        |Real.artanh m - Real.artanh m'| := by
  wlog h : m' ≤ m generalizing m m'
  · rw [abs_sub_comm, abs_sub_comm (Real.artanh m)]
    exact this hm' hm (not_le.1 h).le
  have h1 := abs_lt.1 (abs_inv_mul_lt hd hm)
  have h2 := abs_lt.1 (abs_inv_mul_lt hd hm')
  have h3 : Real.artanh (d⁻¹ * m') ≤ Real.artanh (d⁻¹ * m) :=
    Real.artanh_le_artanh h2.1 h1.2 (mul_le_mul_of_nonneg_left h (by positivity))
  have h4 := psi_monotoneOn hd (abs_lt.1 hm') (abs_lt.1 hm) h
  have h5 := Real.artanh_le_artanh (abs_lt.1 hm').1 (abs_lt.1 hm).2 h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), mul_sub]
  unfold psi at h4
  set a := d * Real.artanh (d⁻¹ * m)
  set b := d * Real.artanh (d⁻¹ * m')
  have hab : 0 ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ d)
    linarith
  -- `a ^ 3 - b ^ 3 ≥ (a - b) ^ 3 / 4`
  have h6 : (a - b) ^ 3 / 4 ≤ a ^ 3 - b ^ 3 := by nlinarith [mul_nonneg hab (sq_nonneg (a + b))]
  linarith

/-- `tanh` is a contraction. -/
theorem abs_sub_le_artanh {m m' : ℝ} (hm : |m| < 1) (hm' : |m'| < 1) :
    |m - m'| ≤ |Real.artanh m - Real.artanh m'| := by
  have hmono : MonotoneOn (fun m => Real.artanh m - m) (Set.Ioo (-1) 1) := by
    have hder : ∀ m ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt (fun m => Real.artanh m - m) (1 / (1 - m ^ 2) - 1) m := fun m hm =>
      (hasDerivAt_artanh (abs_lt.2 hm)).sub (hasDerivAt_id m)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun m hm => (hder m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hder m (interior_subset hm)).differentiableAt.differentiableWithinAt)
      fun m hm => ?_
    replace hm := interior_subset hm
    rw [(hder m hm).deriv, sub_nonneg, le_div_iff₀ (one_sub_sq_pos (abs_lt.2 hm))]
    nlinarith [sq_nonneg m]
  wlog h : m' ≤ m generalizing m m'
  · rw [abs_sub_comm, abs_sub_comm (Real.artanh m)]
    exact this hm' hm (not_le.1 h).le
  have h1 := hmono (abs_lt.1 hm') (abs_lt.1 hm) h
  have h2 := Real.artanh_le_artanh (abs_lt.1 hm').1 (abs_lt.1 hm).2 h
  simp only at h1
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

end CriticalMixing.IsingUpper
