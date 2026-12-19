import CriticalMixing.Shared.Compare
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exponential changes of a finite law

`expLaw p f` is the law proportional to `e ^ f` times `p`, and `expZ p f` is its normalization.

* `mean_sub_log_le_kl` is the variational inequality `E_q f - log E_p e^f ≤ D(q ‖ p)`.
* `hasDerivAt_log_expZ` and `hasDerivAt_mean_expLaw` differentiate along any differentiable path of
  exponents. With `variance_eq` they give the first two derivatives of `log E_p e^f`.

The proof of the variational inequality follows `dual_le_kl` in `Ising/Upper/LogPartition.lean`.
-/

noncomputable section

open Finset

namespace CriticalMixing.Shared

variable {Ω : Type*} [Fintype Ω] {p q f g : Ω → ℝ}

section Mean

theorem mean_add (p f g : Ω → ℝ) : mean p (fun x => f x + g x) = mean p f + mean p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p f g : Ω → ℝ) : mean p (fun x => f x - g x) = mean p f - mean p g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_left (p f : Ω → ℝ) (c : ℝ) : mean p (fun x => c * f x) = c * mean p f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem mean_mul_right (p f : Ω → ℝ) (c : ℝ) : mean p (fun x => f x * c) = mean p f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem mean_sum {ι : Type*} (p : Ω → ℝ) (I : Finset ι) (f : ι → Ω → ℝ) :
    mean p (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, mean p (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_const (hp : IsLaw p) (c : ℝ) : mean p (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

theorem mean_mono (hp : IsLaw p) (h : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.nonneg x)

theorem mean_nonneg (hp : IsLaw p) (h : ∀ x, 0 ≤ f x) : 0 ≤ mean p f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (h x)

theorem variance_eq (hp : IsLaw p) (f : Ω → ℝ) :
    variance p f = mean p (fun x => f x * f x) - mean p f * mean p f := by
  have h : variance p f =
      mean p (fun x => f x * f x - f x * (2 * mean p f) + mean p f * mean p f) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [h, mean_add, mean_sub, mean_mul_right, mean_const hp]
  ring

theorem variance_nonneg (hp : IsLaw p) (f : Ω → ℝ) : 0 ≤ variance p f :=
  mean_nonneg hp fun _ => sq_nonneg _

theorem variance_le_mean_sq (hp : IsLaw p) (f : Ω → ℝ) :
    variance p f ≤ mean p fun x => f x * f x := by
  rw [variance_eq hp]
  linarith [mul_self_nonneg (mean p f)]

end Mean

section ExpLaw

/-- The partition function `E_p e ^ f`. -/
def expZ (p f : Ω → ℝ) : ℝ := ∑ x, p x * Real.exp (f x)

/-- The law with density proportional to `e ^ f` with respect to `p`. -/
def expLaw (p f : Ω → ℝ) (x : Ω) : ℝ := p x * Real.exp (f x) / expZ p f

theorem expZ_pos (hp : IsLaw p) (f : Ω → ℝ) : 0 < expZ p f := by
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset Ω), 0 < p x := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    rw [hp.sum_eq_one] at this
    linarith
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hp.nonneg y) (Real.exp_pos _).le)
    ⟨x, mem_univ x, mul_pos hx (Real.exp_pos _)⟩

theorem expLaw_isLaw (hp : IsLaw p) (f : Ω → ℝ) : IsLaw (expLaw p f) where
  nonneg x := div_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_pos _).le) (expZ_pos hp f).le
  sum_eq_one := by
    unfold expLaw
    rw [← Finset.sum_div]
    exact div_self (expZ_pos hp f).ne'

/-- An exponential change keeps the support. -/
theorem expLaw_pos_iff (hp : IsLaw p) (f : Ω → ℝ) (x : Ω) : 0 < expLaw p f x ↔ 0 < p x := by
  unfold expLaw
  rw [div_pos_iff_of_pos_right (expZ_pos hp f), mul_pos_iff_of_pos_right (Real.exp_pos _)]

theorem expLaw_eq_zero_iff (hp : IsLaw p) (f : Ω → ℝ) (x : Ω) : expLaw p f x = 0 ↔ p x = 0 := by
  unfold expLaw
  simp [(expZ_pos hp f).ne', (Real.exp_pos (f x)).ne']

theorem expZ_zero (hp : IsLaw p) : expZ p (fun _ => 0) = 1 := by
  simp [expZ, hp.sum_eq_one]

theorem expLaw_zero (hp : IsLaw p) : expLaw p (fun _ => 0) = p := by
  funext x
  simp [expLaw, expZ_zero hp]

theorem expZ_const_add (p f : Ω → ℝ) (c : ℝ) :
    expZ p (fun x => c + f x) = Real.exp c * expZ p f := by
  simp only [expZ, Real.exp_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem expLaw_const_add (p f : Ω → ℝ) (c : ℝ) : expLaw p (fun x => c + f x) = expLaw p f := by
  funext x
  have hc := (Real.exp_pos c).ne'
  simp only [expLaw, expZ_const_add, Real.exp_add]
  rw [show p x * (Real.exp c * Real.exp (f x)) = Real.exp c * (p x * Real.exp (f x)) by ring,
    mul_div_mul_left _ _ hc]

theorem expLaw_expLaw (hp : IsLaw p) (f g : Ω → ℝ) :
    expLaw (expLaw p f) g = expLaw p (fun x => f x + g x) := by
  have hZ := (expZ_pos hp f).ne'
  have h : expZ (expLaw p f) g = expZ p (fun x => f x + g x) / expZ p f := by
    simp only [expZ, expLaw, Finset.sum_div, Real.exp_add]
    exact Finset.sum_congr rfl fun x _ => by ring
  funext x
  rw [expLaw, h, expLaw, expLaw, Real.exp_add]
  field_simp

theorem mean_expLaw (p f g : Ω → ℝ) :
    mean (expLaw p f) g = (∑ x, p x * Real.exp (f x) * g x) / expZ p f := by
  simp only [mean, expLaw, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The variational inequality `E_q f - log E_p e^f ≤ D(q ‖ p)`. -/
theorem mean_sub_log_le_kl (hq : IsLaw q) (hp : IsLaw p) (h : ∀ x, p x = 0 → q x = 0)
    (f : Ω → ℝ) : mean q f - Real.log (expZ p f) ≤ kl q p := by
  have hZ := expZ_pos hp f
  have key : ∀ x, q x - expLaw p f x ≤
      q x * Real.log (q x / p x) - q x * f x + q x * Real.log (expZ p f) := by
    intro x
    unfold expLaw
    rcases (hq.nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      have := div_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_pos (f x)).le) hZ.le
      simpa using this
    have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) fun h1 => h0.ne' (h x h1.symm)
    have hl := Real.one_sub_inv_le_log_of_pos
      (show 0 < q x * expZ p f / (p x * Real.exp (f x)) by positivity)
    have e : Real.log (q x * expZ p f / (p x * Real.exp (f x))) =
        Real.log (q x / p x) - f x + Real.log (expZ p f) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul h0.ne' hZ.ne',
        Real.log_mul hpx.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div h0.ne' hpx.ne']
      ring
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hl h0.le
    have e2 : q x * (1 - (q x * expZ p f / (p x * Real.exp (f x)))⁻¹) =
        q x - p x * Real.exp (f x) / expZ p f := by field_simp
    rw [e2] at this
    linarith
  have hs := Finset.sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hq.sum_eq_one, (expLaw_isLaw hp f).sum_eq_one] at hs
  change 1 - 1 ≤ kl q p - mean q f + 1 * _ at hs
  linarith

theorem kl_nonneg_of_ac (hq : IsLaw q) (hp : IsLaw p) (h : ∀ x, p x = 0 → q x = 0) : 0 ≤ kl q p := by
  have := mean_sub_log_le_kl hq hp h fun _ => 0
  rwa [expZ_zero hp, mean_const hq, Real.log_one, sub_zero] at this

end ExpLaw

section Deriv

variable {F G : ℝ → Ω → ℝ} {F' G' : Ω → ℝ} {u : ℝ}

theorem hasDerivAt_expZ (p : Ω → ℝ) (hF : ∀ x, HasDerivAt (fun t => F t x) (F' x) u) :
    HasDerivAt (fun t => expZ p (F t)) (∑ x, p x * Real.exp (F u x) * F' x) u :=
  HasDerivAt.fun_sum fun x _ => ((hF x).exp.const_mul (p x)).congr_deriv (by ring)

/-- The derivative of `log E_p e^F` is the mean of `F'` under the changed law. -/
theorem hasDerivAt_log_expZ (hp : IsLaw p) (hF : ∀ x, HasDerivAt (fun t => F t x) (F' x) u) :
    HasDerivAt (fun t => Real.log (expZ p (F t))) (mean (expLaw p (F u)) F') u := by
  rw [mean_expLaw]
  exact (hasDerivAt_expZ p hF).log (expZ_pos hp (F u)).ne'

/-- The derivative of a mean under the changed law: the mean of the derivative plus a covariance. -/
theorem hasDerivAt_mean_expLaw (hp : IsLaw p) (hF : ∀ x, HasDerivAt (fun t => F t x) (F' x) u)
    (hG : ∀ x, HasDerivAt (fun t => G t x) (G' x) u) :
    HasDerivAt (fun t => mean (expLaw p (F t)) (G t))
      (mean (expLaw p (F u)) G' + (mean (expLaw p (F u)) (fun x => G u x * F' x) -
        mean (expLaw p (F u)) (G u) * mean (expLaw p (F u)) F')) u := by
  have hZ := (expZ_pos hp (F u)).ne'
  have hN : HasDerivAt (fun t => ∑ x, p x * Real.exp (F t x) * G t x)
      (∑ x, p x * Real.exp (F u x) * G' x + ∑ x, p x * Real.exp (F u x) * (G u x * F' x)) u := by
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun x _ =>
      (((hF x).exp.const_mul (p x)).mul (hG x)).congr_deriv (by ring)
  simp_rw [mean_expLaw]
  refine (hN.div (hasDerivAt_expZ p hF) hZ).congr_deriv ?_
  field_simp
  ring

/-- The second derivative of `log E_p e^F`, as the derivative of the first. -/
theorem hasDerivAt_mean_expLaw_self (hp : IsLaw p)
    (hF : ∀ x, HasDerivAt (fun t => F t x) (G u x) u)
    (hG : ∀ x, HasDerivAt (fun t => G t x) (G' x) u) :
    HasDerivAt (fun t => mean (expLaw p (F t)) (G t))
      (mean (expLaw p (F u)) G' + variance (expLaw p (F u)) (G u)) u := by
  rw [variance_eq (expLaw_isLaw hp _)]
  exact hasDerivAt_mean_expLaw hp hF hG

end Deriv

end CriticalMixing.Shared
