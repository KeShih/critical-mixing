import CriticalMixing.HardCore.Lower.Exponent

/-!
# Two-sided bounds for binomial coefficients

Both follow from `factorial_lower` and `factorial_upper`, and are written with `ell x = x log x`.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- The exponent of `C(a + b, a)`. -/
def ent (a b : ℝ) : ℝ := ell (a + b) - ell a - ell b

lemma choose_real (a b : ℕ) :
    ((a + b).choose a : ℝ) * ((a.factorial : ℝ) * b.factorial) = (a + b).factorial := by
  have := choose_fac a b
  rw [← mul_assoc]; exact_mod_cast this

lemma exp_ent (a b : ℝ) : exp (ell (a + b) - (a + b))
    = exp (ent a b) * (exp (ell a - a) * exp (ell b - b)) := by
  rw [← exp_add, ← exp_add]; congr 1; unfold ent; ring

lemma choose_upper (a b : ℕ) :
    ((a + b).choose a : ℝ) ≤
      3 * (√((a : ℝ) + b + 1) / (√((a : ℝ) + 1) * √((b : ℝ) + 1))) * exp (ent a b) := by
  have h := choose_real a b
  have ha := factorial_lower a
  have hb := factorial_lower b
  have hn := factorial_upper (a + b)
  push_cast at hn
  have pa : 0 < √((a : ℝ) + 1) * exp (ell a - a) := by positivity
  have pb : 0 < √((b : ℝ) + 1) * exp (ell b - b) := by positivity
  have hab := mul_le_mul ha hb pb.le (Nat.cast_nonneg _)
  have hc : (0 : ℝ) ≤ ((a + b).choose a : ℝ) := Nat.cast_nonneg _
  have h1 := (mul_le_mul_of_nonneg_left hab hc).trans (h.le.trans hn)
  refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (mul_pos pa pb)
  rw [exp_ent]
  have s1 : √((a : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have s2 : √((b : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

lemma choose_lower (a b : ℕ) :
    √((a : ℝ) + b + 1) / (√((a : ℝ) + 1) * √((b : ℝ) + 1)) * exp (ent a b) / 9 ≤
      ((a + b).choose a : ℝ) := by
  have h := choose_real a b
  have ha := factorial_upper a
  have hb := factorial_upper b
  have hn := factorial_lower (a + b)
  push_cast at hn
  have hab := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  have hc : (0 : ℝ) ≤ ((a + b).choose a : ℝ) := Nat.cast_nonneg _
  have h1 := hn.trans (h.ge.trans (mul_le_mul_of_nonneg_left hab hc))
  have hP : 0 < 9 * ((√((a : ℝ) + 1) * exp (ell a - a)) * (√((b : ℝ) + 1) * exp (ell b - b))) := by
    positivity
  refine le_of_mul_le_mul_right ?_ hP
  have s1 : √((a : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have s2 : √((b : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc √((a : ℝ) + b + 1) / (√((a : ℝ) + 1) * √((b : ℝ) + 1)) * exp (ent a b) / 9 *
        (9 * ((√((a : ℝ) + 1) * exp (ell a - a)) * (√((b : ℝ) + 1) * exp (ell b - b))))
      = √((a : ℝ) + b + 1) * exp (ell ((a : ℝ) + b) - (a + b)) := by rw [exp_ent]; field_simp
    _ ≤ _ := h1
    _ = _ := by ring

end CriticalMixing.HCLower
