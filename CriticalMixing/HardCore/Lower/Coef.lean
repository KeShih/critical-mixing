import CriticalMixing.HardCore.Lower.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The coefficients of `((1+z)^(d+1) + λ)^q`

`coef d q r = ∑ t, C(q,t) λ^t C((d+1)(q-t), r)`. The sharp bound, with the factor `1/√b`, comes from
integrating the polynomial over a circle.
-/

noncomputable section

open Finset

namespace CriticalMixing.HCLower

/-- The weight of the `r`-subsets of `q` blocks of size `d+1`, summed over occupations of empty blocks. -/
def coef (d q r : ℕ) : ℝ :=
  ∑ t ∈ range (q + 1), (q.choose t : ℝ) * lam d ^ t * (((d + 1) * (q - t)).choose r : ℝ)

variable {d : ℕ}

lemma coef_nonneg (hd : 2 ≤ d) (q r : ℕ) : 0 ≤ coef d q r := by
  have := lam_pos hd
  unfold coef; positivity

/-- The generating function, over any point of the complex plane. -/
lemma coef_gen (d q : ℕ) (z : ℂ) :
    ∑ r ∈ range ((d + 1) * q + 1), (coef d q r : ℂ) * z ^ r
      = ((1 + z) ^ (d + 1) + (lam d : ℂ)) ^ q := by
  have h1 : ∀ t ∈ range (q + 1),
      ∑ r ∈ range ((d + 1) * q + 1), ((((d + 1) * (q - t)).choose r : ℕ) : ℂ) * z ^ r
        = (1 + z) ^ ((d + 1) * (q - t)) := by
    intro t _
    have hle : (d + 1) * (q - t) + 1 ≤ (d + 1) * q + 1 := by
      have := Nat.mul_le_mul_left (d + 1) (Nat.sub_le q t); omega
    rw [add_comm 1 z, add_pow]
    refine (Finset.sum_subset (Finset.range_mono hle) fun r _ hr => ?_).symm.trans ?_
    · rw [Finset.mem_range, not_lt] at hr
      have h0 : ((d + 1) * (q - t)).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; simp
    · exact Finset.sum_congr rfl fun r _ => by rw [one_pow, mul_one, mul_comm]
  have h2 : ∀ r, (coef d q r : ℂ) * z ^ r = ∑ t ∈ range (q + 1),
      (q.choose t : ℂ) * (lam d : ℂ) ^ t * ((((d + 1) * (q - t)).choose r : ℕ) * z ^ r) := by
    intro r
    unfold coef
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_comm,
    add_comm ((1 + z) ^ (d + 1)) (lam d : ℂ), add_pow]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.mul_sum, h1 t ht, pow_mul]; ring

lemma coef_gen_real (d q : ℕ) (z : ℝ) :
    ∑ r ∈ range ((d + 1) * q + 1), coef d q r * z ^ r = ((1 + z) ^ (d + 1) + lam d) ^ q := by
  have := coef_gen d q (z : ℂ)
  exact_mod_cast this

/-- The trivial bound on one coefficient. -/
lemma coef_le (hd : 2 ≤ d) (q r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    coef d q r * z ^ r ≤ ((1 + z) ^ (d + 1) + lam d) ^ q := by
  have hl := lam_pos hd
  by_cases hr : r ∈ range ((d + 1) * q + 1)
  · rw [← coef_gen_real]
    exact Finset.single_le_sum (f := fun r => coef d q r * z ^ r)
      (fun i _ => mul_nonneg (coef_nonneg hd q i) (by positivity)) hr
  · have : coef d q r = 0 := by
      unfold coef
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Finset.mem_range, not_lt] at hr
      have := Nat.mul_le_mul_left (d + 1) (Nat.sub_le q t)
      have h0 : ((d + 1) * (q - t)).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; simp
    rw [this, zero_mul]; positivity

/-- Orthogonality of the characters on the circle. -/
lemma integral_char (n : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * x * Complex.I)
      = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ x : ℝ, Complex.exp ((n : ℂ) * x * Complex.I)
        = Complex.exp ((n : ℂ) * Complex.I * x) := fun x => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

/-- A coefficient as a circle integral. -/
lemma coef_integral (d q : ℕ) {r : ℕ} (hr : r ∈ range ((d + 1) * q + 1)) (z : ℝ) :
    ∫ x in (-Real.pi)..Real.pi,
        ((1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)) ^ q
          * Complex.exp (-(r : ℂ) * x * Complex.I)
      = 2 * Real.pi * ((coef d q r : ℂ) * (z : ℂ) ^ r) := by
  have e : ∀ x : ℝ, ((1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)) ^ q
      * Complex.exp (-(r : ℂ) * x * Complex.I)
      = ∑ s ∈ range ((d + 1) * q + 1), (coef d q s : ℂ) * (z : ℂ) ^ s *
          Complex.exp ((((s : ℤ) - (r : ℤ) : ℤ) : ℂ) * x * Complex.I) := by
    intro x
    rw [← coef_gen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc]
    congr 2; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_eq_single r]
    · rw [intervalIntegral.integral_const_mul, integral_char, ite_eq_left (by simp)]; ring
    · intro s _ hs
      rw [intervalIntegral.integral_const_mul, integral_char, ite_eq_right, mul_zero]
      intro h; exact hs (by omega)
    · exact fun h => absurd hr h
  · intro s _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Decay of the modulus of the weight polynomial away from the positive axis. -/
lemma norm_weight_le (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) {x : ℝ} (hx : |x| ≤ Real.pi) :
    ‖(1 + (z : ℂ) * Complex.exp (x * Complex.I)) ^ (d + 1) + (lam d : ℂ)‖ ≤
      (1 + z) ^ (d + 1) * Real.exp (-(2 / Real.pi ^ 2 * ((d + 1) * z / (1 + z) ^ 2) * x ^ 2))
        + lam d := by
  have hl := lam_pos hd
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(lam d : ℂ)‖ = lam d := by simp [abs_of_pos hl]
  rw [h2, norm_pow]
  refine add_le_add ?_ le_rfl
  set w := 4 / Real.pi ^ 2 * (z / (1 + z) ^ 2) * x ^ 2 with hw
  have hsq : ‖1 + (z : ℂ) * Complex.exp (x * Complex.I)‖ ^ 2 ≤ ((1 + z) * Real.exp (-(w / 2))) ^ 2 := by
    have e1 : ‖1 + (z : ℂ) * Complex.exp (x * Complex.I)‖ ^ 2 = 1 + 2 * z * Real.cos x + z ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
      have hc : (Complex.cos x).re = Real.cos x := Complex.cos_ofReal_re x
      have hs : (Complex.sin x).re = Real.sin x := Complex.sin_ofReal_re x
      have hc' : (Complex.cos x).im = 0 := Complex.cos_ofReal_im x
      have hs' : (Complex.sin x).im = 0 := Complex.sin_ofReal_im x
      simp [hc, hs, hc', hs']
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hcos := Real.cos_le_one_sub_mul_cos_sq hx
    have e2 : ((1 + z) * Real.exp (-(w / 2))) ^ 2 = (1 + z) ^ 2 * Real.exp (-w) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    rw [e1, e2]
    have h3 := Real.add_one_le_exp (-w)
    have h4 : (1 + z) ^ 2 * (-w + 1) = (1 + z) ^ 2 - 4 / Real.pi ^ 2 * z * x ^ 2 := by
      rw [hw]; field_simp; ring
    have h5 : (1 + z) ^ 2 * (-w + 1) ≤ (1 + z) ^ 2 * Real.exp (-w) := by gcongr
    have h6 : 2 * z * Real.cos x ≤ 2 * z * (1 - 2 / Real.pi ^ 2 * x ^ 2) := by gcongr
    have h7 : 2 * z * (1 - 2 / Real.pi ^ 2 * x ^ 2) = 2 * z - 4 / Real.pi ^ 2 * z * x ^ 2 := by ring
    nlinarith
  have h1 := le_of_sq_le_sq hsq (by positivity)
  calc ‖1 + (z : ℂ) * Complex.exp (x * Complex.I)‖ ^ (d + 1)
      ≤ ((1 + z) * Real.exp (-(w / 2))) ^ (d + 1) := by gcongr
    _ = (1 + z) ^ (d + 1)
        * Real.exp (-(2 / Real.pi ^ 2 * ((d + 1) * z / (1 + z) ^ 2) * x ^ 2)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; rw [hw]; push_cast; ring

end CriticalMixing.HCLower
