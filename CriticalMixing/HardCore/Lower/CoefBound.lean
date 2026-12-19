import CriticalMixing.HardCore.Lower.Coef

/-!
# The sharp bound on one coefficient

`coef d q r * z^r ≤ ((1+z)^(d+1) + λ)^q / √b`, where `b` is a lower bound for the variance proxy of the sum of
`q` independent block counts.
-/

noncomputable section

open MeasureTheory

namespace CriticalMixing.HCLower

variable {d : ℕ}

/-- The variance proxy of one block at the point `z`. -/
def prox (d : ℕ) (z : ℝ) : ℝ :=
  (1 + z) ^ (d + 1) / ((1 + z) ^ (d + 1) + lam d) *
    (2 / Real.pi ^ 2 * ((d + 1) * z / (1 + z) ^ 2) / (1 + 2 * ((d + 1) * z / (1 + z) ^ 2)))

/-- Gaussian decay of the weight polynomial on the circle of radius `z`. -/
lemma norm_weight_le_exp (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)‖ ≤
      ((1 + z) ^ (d + 1) + lam d) * Real.exp (-(prox d z * x ^ 2)) := by
  have hl := lam_pos hd
  refine (norm_weight_le hd hz hx).trans ?_
  have hpi := Real.pi_pos
  set k := (d + 1 : ℝ) * z / (1 + z) ^ 2 with hk
  have hk0 : 0 < k := by positivity
  set P := (1 + z) ^ (d + 1) with hP
  have hP0 : 0 < P := by positivity
  set y := 2 / Real.pi ^ 2 * k * x ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hx2 : x ^ 2 ≤ Real.pi ^ 2 := sq_le_sq' (by linarith [abs_le.mp hx]) (abs_le.mp hx).2
  have hy2 : y ≤ 2 * k := by
    calc y = 2 * k * (x ^ 2 / Real.pi ^ 2) := by rw [hy]; ring
      _ ≤ 2 * k * 1 := by
          gcongr; rw [div_le_one (by positivity)]; exact hx2
      _ = 2 * k := mul_one _
  have e1 : Real.exp (-y) ≤ 1 - y / (1 + 2 * k) := by
    have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      have := Real.add_one_le_exp y; linarith
    have h2 : 1 / (1 + y) = 1 - y / (1 + y) := by field_simp; ring
    have h3 : y / (1 + 2 * k) ≤ y / (1 + y) := by gcongr
    linarith
  have e2 : prox d z * x ^ 2 = P / (P + lam d) * (y / (1 + 2 * k)) := by
    unfold prox; rw [← hk, ← hP, hy]; ring
  have e3 := Real.add_one_le_exp (-(prox d z * x ^ 2))
  have hS : 0 < P + lam d := by positivity
  calc P * Real.exp (-y) + lam d ≤ P * (1 - y / (1 + 2 * k)) + lam d := by gcongr
    _ = (P + lam d) * (1 - P / (P + lam d) * (y / (1 + 2 * k))) := by field_simp; ring
    _ ≤ (P + lam d) * Real.exp (-(prox d z * x ^ 2)) := by
        gcongr; rw [← e2]; linarith

/-- **The sharp coefficient bound.** -/
theorem coef_sharp (hd : 2 ≤ d) (q r : ℕ) {z b : ℝ} (hz : 0 < z) (hb : 0 < b)
    (hb' : b ≤ q * prox d z) :
    coef d q r * z ^ r ≤ ((1 + z) ^ (d + 1) + lam d) ^ q / √b := by
  have hl := lam_pos hd
  have hpi := Real.pi_pos
  set S := (1 + z) ^ (d + 1) + lam d with hS
  have hS0 : 0 < S := by positivity
  by_cases hr : r ∈ Finset.range ((d + 1) * q + 1)
  · have hint := coef_integral d q hr z
    have hc := coef_nonneg hd q r
    have hn : ‖(2 * Real.pi * ((coef d q r : ℂ) * (z : ℂ) ^ r) : ℂ)‖
        = 2 * Real.pi * (coef d q r * z ^ r) := by
      have e : (2 * Real.pi * ((coef d q r : ℂ) * (z : ℂ) ^ r) : ℂ)
          = ((2 * Real.pi * (coef d q r * z ^ r) : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖((1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)) ^ q
          * Complex.exp (-(r : ℂ) * x * Complex.I)‖ ≤ S ^ q * Real.exp (-b * x ^ 2) := by
      intro x hx
      have h1 := norm_weight_le_exp hd hz (abs_le.mpr ⟨hx.1, hx.2⟩)
      have h2 : ‖Complex.exp (-(r : ℂ) * x * Complex.I)‖ = 1 := by
        have : -(r : ℂ) * x * Complex.I = ((-(r : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_pow, h2, mul_one]
      calc ‖(1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)‖ ^ q
          ≤ (S * Real.exp (-(prox d z * x ^ 2))) ^ q := by gcongr
        _ = S ^ q * Real.exp (-(q * prox d z * x ^ 2)) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
        _ ≤ S ^ q * Real.exp (-b * x ^ 2) := by
            gcongr
            have := mul_le_mul_of_nonneg_right hb' (sq_nonneg x)
            linarith
    have hle : -Real.pi ≤ Real.pi := by linarith
    have hgi : Integrable (fun x : ℝ => S ^ q * Real.exp (-b * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul _
    have h3 : ‖∫ x in (-Real.pi)..Real.pi,
        ((1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)) ^ q
          * Complex.exp (-(r : ℂ) * x * Complex.I)‖ ≤ S ^ q * √(Real.pi / b) := by
      calc _ ≤ ∫ x in (-Real.pi)..Real.pi, S ^ q * Real.exp (-b * x ^ 2) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hgi.intervalIntegrable
            exact Filter.Eventually.of_forall fun x hx => hpt x ⟨hx.1.le, hx.2⟩
        _ ≤ ∫ x : ℝ, S ^ q * Real.exp (-b * x ^ 2) := by
            rw [intervalIntegral.integral_of_le hle]
            exact setIntegral_le_integral hgi
              (Filter.Eventually.of_forall fun x => by positivity)
        _ = S ^ q * √(Real.pi / b) := by rw [integral_const_mul, integral_gaussian]
    rw [hint, hn, Real.sqrt_div hpi.le] at h3
    have hsp : √Real.pi ≤ 2 * Real.pi := by
      have h4 := Real.pi_gt_three
      calc √Real.pi ≤ √(Real.pi ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.pi := Real.sqrt_sq hpi.le
        _ ≤ 2 * Real.pi := by linarith
    have hsb : 0 < √b := Real.sqrt_pos.mpr hb
    have h5 : 2 * Real.pi * (coef d q r * z ^ r) ≤ 2 * Real.pi * (S ^ q / √b) := by
      refine h3.trans ?_
      calc S ^ q * (√Real.pi / √b) ≤ S ^ q * (2 * Real.pi / √b) := by gcongr
        _ = 2 * Real.pi * (S ^ q / √b) := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  · have : coef d q r = 0 := by
      unfold coef
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.mem_range, not_lt] at hr
      have := Nat.mul_le_mul_left (d + 1) (Nat.sub_le q t)
      have h0 : ((d + 1) * (q - t)).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; simp
    rw [this, zero_mul]; positivity

end CriticalMixing.HCLower
