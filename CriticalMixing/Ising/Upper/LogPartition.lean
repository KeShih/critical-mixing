import CriticalMixing.Ising.Upper.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The log partition function along a line of tilts

For a law `p` and a function `f`, the derivatives of `u ↦ log p(e^{uf})` are the mean and the variance
of `f` under the tilted law. `log_mgf_le` integrates a variance bound twice, and `dual_le_kl` is the
dual inequality (2.5). The last part specializes to linear functions of the spins.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper

section General

variable {Ω : Type} [Fintype Ω] {p f : Ω → ℝ}

/-- The partition function `p(e^{uf})`. -/
def mgf (p f : Ω → ℝ) (u : ℝ) : ℝ := ∑ x, p x * Real.exp (u * f x)

/-- The law with density proportional to `e^{uf}` with respect to `p`. -/
def tilt (p f : Ω → ℝ) (u : ℝ) (x : Ω) : ℝ := p x * Real.exp (u * f x) / mgf p f u

theorem mgf_pos (hp : IsLaw p) (f : Ω → ℝ) (u : ℝ) : 0 < mgf p f u := by
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset Ω), 0 < p x := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    rw [hp.sum_eq_one] at this; linarith
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hp.nonneg y) (Real.exp_pos _).le)
    ⟨x, mem_univ x, mul_pos hx (Real.exp_pos _)⟩

theorem tilt_isLaw (hp : IsLaw p) (f : Ω → ℝ) (u : ℝ) : IsLaw (tilt p f u) where
  nonneg x := div_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_pos _).le) (mgf_pos hp f u).le
  sum_eq_one := by
    unfold tilt; rw [← Finset.sum_div]; exact div_self (mgf_pos hp f u).ne'

theorem tilt_zero (hp : IsLaw p) : tilt p f 0 = p := by
  funext x; simp [tilt, mgf, hp.sum_eq_one]

theorem variance_eq (hp : IsLaw p) (f : Ω → ℝ) :
    variance p f = ∑ x, p x * f x ^ 2 - mean p f ^ 2 := by
  have h : ∀ x, p x * (f x - mean p f) ^ 2 =
      p x * f x ^ 2 - p x * f x * (2 * mean p f) + p x * mean p f ^ 2 := fun x => by ring
  unfold variance
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hp.sum_eq_one]
  change _ - mean p f * _ + _ = _
  ring

theorem hasDerivAt_moment (p f g : Ω → ℝ) (u : ℝ) :
    HasDerivAt (fun u => ∑ x, p x * g x * Real.exp (u * f x))
      (∑ x, p x * (g x * f x) * Real.exp (u * f x)) u := by
  refine HasDerivAt.fun_sum fun x _ => ?_
  refine (((hasDerivAt_id u).mul_const (f x)).exp.const_mul (p x * g x)).congr_deriv ?_
  simp only [id]; ring

theorem hasDerivAt_mgf (p f : Ω → ℝ) (u : ℝ) :
    HasDerivAt (mgf p f) (∑ x, p x * f x * Real.exp (u * f x)) u := by
  have h := hasDerivAt_moment p f (fun _ => 1) u
  simp only [mul_one, one_mul] at h
  exact h

theorem mean_tilt (p f : Ω → ℝ) (u : ℝ) :
    mean (tilt p f u) f = (∑ x, p x * f x * Real.exp (u * f x)) / mgf p f u := by
  unfold mean tilt; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem hasDerivAt_log_mgf (hp : IsLaw p) (f : Ω → ℝ) (u : ℝ) :
    HasDerivAt (fun u => Real.log (mgf p f u)) (mean (tilt p f u) f) u := by
  rw [mean_tilt]; exact (hasDerivAt_mgf p f u).log (mgf_pos hp f u).ne'

theorem hasDerivAt_mean_tilt (hp : IsLaw p) (f : Ω → ℝ) (u : ℝ) :
    HasDerivAt (fun u => mean (tilt p f u) f) (variance (tilt p f u) f) u := by
  have hZ := (mgf_pos hp f u).ne'
  have e : (fun u => mean (tilt p f u) f) =
      fun u => (∑ x, p x * f x * Real.exp (u * f x)) / mgf p f u := funext (mean_tilt p f)
  rw [e]
  refine ((hasDerivAt_moment p f f u).div (hasDerivAt_mgf p f u) hZ).congr_deriv ?_
  rw [variance_eq (tilt_isLaw hp f u), mean_tilt]
  have h2 : ∑ x, tilt p f u x * f x ^ 2 =
      (∑ x, p x * (f x * f x) * Real.exp (u * f x)) / mgf p f u := by
    unfold tilt; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2]
  generalize (∑ x, p x * (f x * f x) * Real.exp (u * f x)) = A
  generalize (∑ x, p x * f x * Real.exp (u * f x)) = B
  field_simp

/-- A variance bound along the segment bounds the log partition function. -/
theorem log_mgf_le (hp : IsLaw p) {K : ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, variance (tilt p f u) f ≤ K) :
    Real.log (mgf p f 1) ≤ mean p f + K / 2 := by
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, mean (tilt p f u) f ≤ mean p f + K * u := by
    have hm : MonotoneOn (fun u => K * u - mean (tilt p f u) f) (Set.Icc (0 : ℝ) 1) := by
      have hd : ∀ u, HasDerivAt (fun u => K * u - mean (tilt p f u) f)
          (K - variance (tilt p f u) f) u := fun u =>
        (((hasDerivAt_id u).const_mul K).sub (hasDerivAt_mean_tilt hp f u)).congr_deriv (by simp)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun u _ => (hd u).continuousAt.continuousWithinAt)
        (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [(hd u).deriv]
      linarith [h u (interior_subset hu)]
    intro u hu
    have := hm (Set.left_mem_Icc.2 zero_le_one) hu hu.1
    simp only [mul_zero, tilt_zero hp] at this
    linarith
  have hm : MonotoneOn (fun u => mean p f * u + K / 2 * u ^ 2 - Real.log (mgf p f u))
      (Set.Icc (0 : ℝ) 1) := by
    have hd : ∀ u, HasDerivAt (fun u => mean p f * u + K / 2 * u ^ 2 - Real.log (mgf p f u))
        (mean p f + K * u - mean (tilt p f u) f) u := fun u =>
      ((((hasDerivAt_id u).const_mul (mean p f)).add ((hasDerivAt_pow 2 u).const_mul (K / 2))).sub
        (hasDerivAt_log_mgf hp f u)).congr_deriv (by simp; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [(hd u).deriv]
    linarith [h1 u (interior_subset hu)]
  have h2 := hm (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : mgf p f 0 = 1 := by simp [mgf, hp.sum_eq_one]
  simp only [h0] at h2
  norm_num at h2
  linarith

/-- The dual inequality (2.5). -/
theorem dual_le_kl {q : Ω → ℝ} (hq : IsLaw q) (hp : IsLaw p) (h : ∀ x, p x = 0 → q x = 0)
    (f : Ω → ℝ) : mean q f - Real.log (mgf p f 1) ≤ kl q p := by
  have hZ := mgf_pos hp f 1
  have key : ∀ x, q x - p x * Real.exp (1 * f x) / mgf p f 1 ≤
      q x * Real.log (q x / p x) - q x * f x + q x * Real.log (mgf p f 1) := by
    intro x
    rcases (hq.nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      have := div_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_pos (1 * f x)).le) hZ.le
      simpa using this
    have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) fun h1 => h0.ne' (h x h1.symm)
    have hl := Real.one_sub_inv_le_log_of_pos
      (show 0 < q x * mgf p f 1 / (p x * Real.exp (1 * f x)) by positivity)
    have e : Real.log (q x * mgf p f 1 / (p x * Real.exp (1 * f x))) =
        Real.log (q x / p x) - f x + Real.log (mgf p f 1) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul h0.ne' hZ.ne',
        Real.log_mul hpx.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div h0.ne' hpx.ne']
      ring
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hl h0.le
    have e2 : q x * (1 - (q x * mgf p f 1 / (p x * Real.exp (1 * f x)))⁻¹) =
        q x - p x * Real.exp (1 * f x) / mgf p f 1 := by field_simp
    rw [e2] at this; linarith
  have hs := Finset.sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hq.sum_eq_one] at hs
  change 1 - mgf p f 1 / mgf p f 1 ≤ kl q p - mean q f + 1 * _ at hs
  rw [div_self hZ.ne'] at hs
  linarith

theorem kl_nonneg' {q : Ω → ℝ} (hq : IsLaw q) (hp : IsLaw p) (h : ∀ x, p x = 0 → q x = 0) :
    0 ≤ kl q p := by
  have := dual_le_kl hq hp h fun _ => 0
  simpa [mean, mgf, hp.sum_eq_one] using this

end General

section Linear

variable {V : Type} [Fintype V] [DecidableEq V] {p : (V → Bool) → ℝ}

/-- The linear function `⟨a, X⟩`. -/
def lin (a : V → ℝ) (σ : V → Bool) : ℝ := ∑ i, a i * spin (σ i)

theorem mean_lin (p : (V → Bool) → ℝ) (a : V → ℝ) : mean p (lin a) = ∑ i, a i * smean p i := by
  unfold mean lin smean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

theorem scov_comm (p : (V → Bool) → ℝ) (i j : V) : scov p i j = scov p j i := by
  unfold scov
  rw [mul_comm (smean p i)]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [mul_comm (spin (σ i))]

theorem variance_lin (hp : IsLaw p) (a : V → ℝ) :
    variance p (lin a) = ∑ i, ∑ j, a i * a j * scov p i j := by
  rw [variance_eq hp, mean_lin]
  have h1 : ∑ σ, p σ * lin a σ ^ 2 =
      ∑ i, ∑ j, a i * a j * ∑ σ, p σ * (spin (σ i) * spin (σ j)) := by
    unfold lin
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ i, a i * smean p i) ^ 2 = ∑ i, ∑ j, a i * a j * (smean p i * smean p j) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold scov; ring

/-- Row sums of the covariance matrix bound the variance of a linear function (2.12). -/
theorem variance_lin_le (hp : IsLaw p) {a : V → ℝ} {I : Finset V} (ha : ∀ i, i ∉ I → a i = 0)
    {R : ℝ} (hR : ∀ i ∈ I, ∑ j, |scov p i j| ≤ R * svar p i) :
    variance p (lin a) ≤ R * ∑ i ∈ I, svar p i * a i ^ 2 := by
  rw [variance_lin hp]
  have h1 : ∑ i, ∑ j, a i * a j * scov p i j ≤
      ∑ i, ∑ j, (a i ^ 2 * |scov p i j| / 2 + a j ^ 2 * |scov p j i| / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [scov_comm p j i]
    have h2 : a i * a j * scov p i j ≤ |a i * a j| * |scov p i j| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |a i * a j| ≤ (a i ^ 2 + a j ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a i - a j), sq_nonneg (a i + a j)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (scov p i j))]
  refine h1.trans (le_of_eq_of_le (b := ∑ i, a i ^ 2 * ∑ j, |scov p i j|) ?_ ?_)
  · simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => a j ^ 2 * |scov p j i| / 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [ha i hi]; simp,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    nlinarith [mul_le_mul_of_nonneg_left (hR i hi) (sq_nonneg (a i))]

/-- Tilting an Ising law by a linear function changes its fields. -/
theorem tilt_pinLaw (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool)
    (g a : V → ℝ) (u : ℝ) :
    tilt (pinLaw J G S τ g) (lin a) u = pinLaw J G S τ fun i => g i + u * a i := by
  have hZ : (0 : ℝ) < ∑ σ, pinWeight J G S τ g σ := sum_pinWeight_pos
  have hw : ∀ σ, pinWeight J G S τ g σ * Real.exp (u * lin a σ) =
      pinWeight J G S τ (fun i => g i + u * a i) σ := by
    intro σ
    unfold pinWeight
    split_ifs
    · rw [← Real.exp_add, lin, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  have hw' : ∀ σ, pinLaw J G S τ g σ * Real.exp (u * lin a σ) =
      pinWeight J G S τ (fun i => g i + u * a i) σ / ∑ σ, pinWeight J G S τ g σ := by
    intro σ; rw [← hw, pinLaw, gibbs]; ring
  funext σ
  unfold tilt mgf
  simp_rw [hw']
  rw [← Finset.sum_div, pinLaw, gibbs]
  field_simp

theorem tilt_critLaw [Interaction] (Δ : ℕ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (a : V → ℝ)
    (u : ℝ) : tilt (critLaw Δ G S τ 0) (lin a) u = critLaw Δ G S τ fun i => u * a i := by
  unfold critLaw; rw [tilt_pinLaw]; simp

end Linear

end CriticalMixing.IsingUpper
