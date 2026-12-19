import CriticalMixing.HardCore.Lower.Sums
import CriticalMixing.HardCore.Lower.Exponent

/-!
# Decay of the exponent in real form

`r` is the number of internally paired half-edges, `r0` its central value, `M = S^2`.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

variable {r r0 M S a : ℝ}

/-- The quadratic form controlling `J`. -/
def quad (r r0 : ℝ) : ℝ := (r - r0) ^ 2 / (2 * max r r0)

lemma quad_nonneg (hr : 0 ≤ r) : 0 ≤ quad r r0 := by
  have := le_max_left r r0
  unfold quad; positivity

lemma quad_ge (_hr : 0 ≤ r) (h0 : 0 < r0) {B : ℝ} (hB : r0 ≤ B) :
    |r - r0| ^ 2 / (2 * (B + |r - r0|)) ≤ quad r r0 := by
  have h1 : max r r0 ≤ B + |r - r0| := by
    refine max_le ?_ ?_
    · have := le_abs_self (r - r0); linarith
    · have := abs_nonneg (r - r0); linarith
  have h2 : 0 < max r r0 := lt_max_of_lt_right h0
  unfold quad
  rw [sq_abs]
  gcongr

/-- Linear lower bound at scale `S`. -/
lemma quad_linear_scale (hr : 0 ≤ r) (h0 : 0 < r0) (hS : 1 ≤ S) (ha : 0 ≤ a) (hB : r0 ≤ a * S ^ 2) :
    (|r - r0| / S / (a + 1) - 1) / 2 ≤ quad r r0 := by
  have hS0 : 0 < S := by linarith
  refine le_trans ?_ (quad_ge hr h0 hB)
  set s := |r - r0| / S with hs
  have hs0 : 0 ≤ s := by positivity
  have e : |r - r0| = s * S := by rw [hs]; field_simp
  rw [e]
  have h1 := quad_linear hs0 ha
  have hB0 : 0 < a * S ^ 2 + s * S := by
    have : 0 < a * S ^ 2 := h0.trans_le hB
    positivity
  have h2 : s ^ 2 / (a + s) ≤ (s * S) ^ 2 / (a * S ^ 2 + s * S) := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_le_div_iff₀ (by positivity) hB0]
      have h3 : s * S ≤ s * S ^ 2 := by
        have : S ≤ S ^ 2 := by nlinarith
        gcongr
      have h4 : a * S ^ 2 + s * S ≤ (a + s) * S ^ 2 := by linarith
      calc s ^ 2 * (a * S ^ 2 + s * S) ≤ s ^ 2 * ((a + s) * S ^ 2) := by gcongr
        _ = _ := by ring
  have h5 : (s * S) ^ 2 / (2 * (a * S ^ 2 + s * S)) = (s * S) ^ 2 / (a * S ^ 2 + s * S) / 2 := by
    rw [div_div]; ring_nf
  rw [h5]; linarith

/-- Quartic lower bound at scale `M`. -/
lemma quad_quartic (hr : 0 ≤ r) (h0 : 0 < r0) (hM : 0 < M) (ha : 0 ≤ a) (hB : r0 ≤ a * M) :
    M * min 1 ((|r - r0| / M) ^ 4) / (2 * (a + 1)) ≤ quad r r0 := by
  refine le_trans ?_ (quad_ge hr h0 hB)
  set y := |r - r0| / M with hy
  have hy0 : 0 ≤ y := by positivity
  have e : |r - r0| = y * M := by rw [hy]; field_simp
  rw [e]
  have hden : 0 < a * M + y * M := by
    have : 0 < a * M := h0.trans_le hB
    positivity
  have h1 : min 1 (y ^ 4) * (a + y) ≤ y ^ 2 * (a + 1) := by
    rcases le_total y 1 with h | h
    · have h2 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0 h (by norm_num)
      calc min 1 (y ^ 4) * (a + y) ≤ y ^ 4 * (a + y) := by gcongr; exact min_le_right _ _
        _ ≤ y ^ 2 * (a + 1) := by gcongr
    · have h2 : y ≤ y ^ 2 := by nlinarith
      have h3 : 1 ≤ y ^ 2 := one_le_pow₀ h
      calc min 1 (y ^ 4) * (a + y) ≤ 1 * (a + y) := by gcongr; exact min_le_left _ _
        _ ≤ y ^ 2 * (a + 1) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc M * min 1 (y ^ 4) * (2 * (a * M + y * M)) = 2 * M ^ 2 * (min 1 (y ^ 4) * (a + y)) := by ring
    _ ≤ 2 * M ^ 2 * (y ^ 2 * (a + 1)) := by gcongr
    _ = _ := by ring

/-- Far from the centre the quadratic form is of order `M`. -/
lemma quad_far (hr : 0 ≤ r) (h0 : 0 < r0) (hM : 0 < M) (hB : r0 ≤ 9 / 4 * M)
    (hρ : M / 8 ≤ |r - r0|) : M / 304 ≤ quad r r0 := by
  refine le_trans ?_ (quad_ge hr h0 hB)
  set ρ := |r - r0|
  have hρ0 : 0 < ρ := by linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hρ hM.le, mul_le_mul_of_nonneg_left hρ hρ0.le]

/-- Two fourth powers control the fourth power of a sum, also after truncation at `1`. -/
lemma min_quartic {x y z : ℝ} (hxy : |x| ≤ |y| + z) (_hz : 0 ≤ z) :
    min 1 (x ^ 4) ≤ 8 * min 1 (y ^ 4) + 8 * min 1 (z ^ 4) := by
  have h1 : x ^ 4 ≤ 8 * y ^ 4 + 8 * z ^ 4 := by
    have e1 : x ^ 4 = |x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have e2 : y ^ 4 = |y| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e1, e2]
    have h2 : |x| ^ 4 ≤ (|y| + z) ^ 4 := by gcongr
    have h3 : (|y| + z) ^ 4 ≤ 8 * |y| ^ 4 + 8 * z ^ 4 := by
      have h4 : (|y| + z) ^ 2 ≤ 2 * (|y| ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (|y| - z)]
      have h5 : (|y| ^ 2 + z ^ 2) ^ 2 ≤ 2 * (|y| ^ 4 + z ^ 4) := by
        nlinarith [sq_nonneg (|y| ^ 2 - z ^ 2)]
      calc (|y| + z) ^ 4 = ((|y| + z) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (|y| ^ 2 + z ^ 2)) ^ 2 := by gcongr
        _ = 4 * (|y| ^ 2 + z ^ 2) ^ 2 := by ring
        _ ≤ _ := by linarith
    linarith
  have hy0 : 0 ≤ min 1 (y ^ 4) := le_min zero_le_one (by positivity)
  have hz0 : 0 ≤ min 1 (z ^ 4) := le_min zero_le_one (by positivity)
  rcases le_total 1 (y ^ 4) with hy | hy
  · rw [min_eq_left hy]; have := min_le_left 1 (x ^ 4); linarith
  rcases le_total 1 (z ^ 4) with hz' | hz'
  · rw [min_eq_left hz']; have := min_le_left 1 (x ^ 4); linarith
  rw [min_eq_right hy, min_eq_right hz']
  exact (min_le_right _ _).trans h1

/-- `e^{-x} ≤ 1/x`. -/
lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le hx
  have := add_one_le_exp x; linarith

/-- `x^2 e^{-x} ≤ 2`. -/
lemma sq_mul_exp_neg {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp (-x) ≤ 2 := by
  have h1 := quadratic_le_exp_of_nonneg hx
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  nlinarith

end CriticalMixing.HCLower
