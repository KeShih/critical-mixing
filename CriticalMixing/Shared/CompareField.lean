import CriticalMixing.Shared.CompareTilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Restricted field comparison

Proof of `FieldComparison`. With `y_i(u, x) = 1 - u + u ξ_i(x) / π_i(x)`, the function
`G(u) = log E_π ∏_{i ∈ I} y_i(u, X_i) ^ (1 / R)` has `G(0) = G'(0) = 0` and is concave on `[0, s)`, since
the covariance row sums bound the variance in `G''`. So `G ≤ 0`, and the variational inequality together
with concavity of the logarithm gives `u ∑ D(ξ_i ‖ π_i) ≤ R D(ξ ‖ π)` for every `u < s`.
-/

noncomputable section

open Finset

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The one-site likelihood ratio of Bernoulli laws of means `q` and `p`. -/
def ratio (p q : ℝ) (b : Bool) : ℝ := if b then q / p else (1 - q) / (1 - p)

theorem ratio_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    0 ≤ ratio p q b := by
  cases b
  · exact div_nonneg (by linarith) (by linarith)
  · exact div_nonneg hq0 hp0.le

/-- The interpolated likelihood ratio is positive before the endpoint. -/
theorem interp_pos {r u : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ u) (h1 : u < 1) : 0 < 1 - u + u * r := by
  nlinarith [mul_nonneg h0 hr]

/-- The exponent `R⁻¹ ∑_{i ∈ I} log y_i(u, X_i)`. -/
def fieldExp (I : Finset V) (R : ℝ) (p q : V → ℝ) (u : ℝ) (σ : V → Bool) : ℝ :=
  R⁻¹ * ∑ i ∈ I, Real.log (1 - u + u * ratio (p i) (q i) (σ i))

/-- The derivative of `log y` in the parameter. -/
def slope (r u : ℝ) : ℝ := (r - 1) / (1 - u + u * r)

theorem hasDerivAt_log_interp {r u : ℝ} (h : 0 < 1 - u + u * r) :
    HasDerivAt (fun t => Real.log (1 - t + t * r)) (slope r u) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t + t * r) (r - 1) u :=
    (((hasDerivAt_id u).const_sub 1).add ((hasDerivAt_id u).mul_const r)).congr_deriv (by ring)
  exact h1.log h.ne'

theorem hasDerivAt_slope {r u : ℝ} (h : 0 < 1 - u + u * r) :
    HasDerivAt (fun t => slope r t) (-(slope r u * slope r u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t + t * r) (r - 1) u :=
    (((hasDerivAt_id u).const_sub 1).add ((hasDerivAt_id u).mul_const r)).congr_deriv (by ring)
  refine ((hasDerivAt_const u (r - 1)).div h1 h.ne').congr_deriv ?_
  have := h.ne'
  unfold slope
  field_simp
  ring

section Setup

variable {π ξ : (V → Bool) → ℝ} {I : Finset V} {R : ℝ} {p q : V → ℝ} {u : ℝ}

/-- The exponential change by `fieldExp` is the tilt by `ratioField`. -/
theorem expLaw_fieldExp (π : (V → Bool) → ℝ)
    (hy : ∀ i ∈ I, ∀ b, 0 < 1 - u + u * ratio (p i) (q i) b) :
    expLaw π (fieldExp I R p q u) = tilt π (ratioField I R p q u) := by
  have e : fieldExp I R p q u = fun σ =>
      R⁻¹ * ∑ i ∈ I, Real.log (1 - u + u * ratio (p i) (q i) false) +
        lin (ratioField I R p q u) σ := by
    funext σ
    unfold fieldExp lin
    rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [ratioField, hi],
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := (hy i hi true).ne'
    have h0 := (hy i hi false).ne'
    rw [fun_eq_occ (fun b => Real.log (1 - u + u * ratio (p i) (q i) b)) σ i]
    simp only [ratio, ite_true, ite_false, Bool.false_eq_true] at h1 h0 ⊢
    rw [ratioField, ite_eq_left hi, Real.log_div h1 h0]
    ring
  rw [e, expLaw_const_add, tilt_eq]

theorem mean_ratio (hπ : IsLaw π) {i : V} (h0 : 0 < marg π i) (h1 : marg π i < 1) (c : ℝ) :
    mean π (fun σ => ratio (marg π i) c (σ i)) = 1 := by
  rw [mean_fun hπ i (ratio (marg π i) c)]
  have h2 : 1 - marg π i ≠ 0 := by linarith
  simp only [ratio, ite_true, ite_false, Bool.false_eq_true]
  field_simp
  ring

/-- The second derivative of `G` is nonpositive. -/
theorem second_deriv_nonpos (hπ : IsLaw π) (hR : 0 < R)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, |covar π i j| ≤ R * covar π i i) (f : V → Bool → ℝ) :
    mean π (fun σ => R⁻¹ * ∑ i ∈ I, -(f i (σ i) * f i (σ i))) +
      variance π (fun σ => R⁻¹ * ∑ i ∈ I, f i (σ i)) ≤ 0 := by
  have e : (fun σ : V → Bool => R⁻¹ * ∑ i ∈ I, f i (σ i)) = fun σ =>
      R⁻¹ * ∑ i ∈ I, f i false + ∑ i ∈ I, (R⁻¹ * (f i true - f i false)) * occ σ i := by
    funext σ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fun_eq_occ (f i) σ i]
    ring
  have h1 := variance_lin_le hπ hrow (R⁻¹ * ∑ i ∈ I, f i false)
    fun i => R⁻¹ * (f i true - f i false)
  rw [← e] at h1
  have h2 : ∀ i ∈ I, (f i true - f i false) ^ 2 * covar π i i ≤
      mean π fun σ => f i (σ i) * f i (σ i) := by
    intro i _
    have h3 := variance_le_mean_sq hπ fun σ => f i (σ i)
    have h4 := variance_lin hπ {i} (f i false) fun i => f i true - f i false
    simp only [Finset.sum_singleton] at h4
    simp_rw [← fun_eq_occ (f i)] at h4
    rw [h4] at h3
    linarith
  have h5 : mean π (fun σ => R⁻¹ * ∑ i ∈ I, -(f i (σ i) * f i (σ i))) =
      -(R⁻¹ * ∑ i ∈ I, mean π fun σ => f i (σ i) * f i (σ i)) := by
    rw [mean_mul_left, ← mean_sum, ← mul_neg]
    congr 1
    simp only [mean, Finset.sum_neg_distrib, mul_neg]
  have h6 : R * ∑ i ∈ I, (R⁻¹ * (f i true - f i false)) ^ 2 * covar π i i =
      R⁻¹ * ∑ i ∈ I, (f i true - f i false) ^ 2 * covar π i i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (inv_nonneg.2 hR.le)
  rw [h5]
  rw [h6] at h1
  linarith

/-- The function `G` is nonpositive on `[0, s)`. -/
theorem log_expZ_fieldExp_nonpos (hπ : IsLaw π) (hq0 : ∀ i ∈ I, 0 ≤ q i) (hq1 : ∀ i ∈ I, q i ≤ 1)
    (hR : 0 < R) {s : ℝ} (hs1 : s ≤ 1) (hp : ∀ i ∈ I, 0 < marg π i ∧ marg π i < 1)
    (hrow : ∀ u, 0 ≤ u → u < s → ∀ i ∈ I,
      ∑ j ∈ I, |covar (tilt π (ratioField I R (marg π) q u)) i j| ≤
        R * covar (tilt π (ratioField I R (marg π) q u)) i i)
    (hu0 : 0 ≤ u) (hus : u < s) : Real.log (expZ π (fieldExp I R (marg π) q u)) ≤ 0 := by
  have hy : ∀ t ∈ Set.Ico 0 s, ∀ i ∈ I, ∀ b, 0 < 1 - t + t * ratio (marg π i) (q i) b :=
    fun t ht i hi b => interp_pos (ratio_nonneg (hp i hi).1 (hp i hi).2 (hq0 i hi) (hq1 i hi) b)
      ht.1 (ht.2.trans_le hs1)
  let F' : ℝ → (V → Bool) → ℝ := fun t σ => R⁻¹ * ∑ i ∈ I, slope (ratio (marg π i) (q i) (σ i)) t
  let F'' : ℝ → (V → Bool) → ℝ := fun t σ => R⁻¹ * ∑ i ∈ I,
    -(slope (ratio (marg π i) (q i) (σ i)) t * slope (ratio (marg π i) (q i) (σ i)) t)
  have hF : ∀ t ∈ Set.Ico 0 s, ∀ σ,
      HasDerivAt (fun t => fieldExp I R (marg π) q t σ) (F' t σ) t := fun t ht σ =>
    (HasDerivAt.fun_sum fun i hi => hasDerivAt_log_interp (hy t ht i hi (σ i))).const_mul _
  have hF' : ∀ t ∈ Set.Ico 0 s, ∀ σ, HasDerivAt (fun t => F' t σ) (F'' t σ) t := fun t ht σ =>
    (HasDerivAt.fun_sum fun i hi => hasDerivAt_slope (hy t ht i hi (σ i))).const_mul _
  let g : ℝ → ℝ := fun t => mean (expLaw π (fieldExp I R (marg π) q t)) (F' t)
  have hG : ∀ t ∈ Set.Ico 0 s,
      HasDerivAt (fun t => Real.log (expZ π (fieldExp I R (marg π) q t))) (g t) t :=
    fun t ht => hasDerivAt_log_expZ hπ (hF t ht)
  have hg : ∀ t ∈ Set.Ico 0 s, HasDerivAt g
      (mean (expLaw π (fieldExp I R (marg π) q t)) (F'' t) +
        variance (expLaw π (fieldExp I R (marg π) q t)) (F' t)) t :=
    fun t ht => hasDerivAt_mean_expLaw_self hπ (hF t ht) (hF' t ht)
  have h0s : (0 : ℝ) ∈ Set.Ico 0 s := ⟨le_rfl, hu0.trans_lt hus⟩
  have hz : fieldExp I R (marg π) q 0 = fun _ => 0 := by
    funext σ
    simp [fieldExp]
  have hg0 : g 0 = 0 := by
    change mean (expLaw π (fieldExp I R (marg π) q 0)) (F' 0) = 0
    rw [hz, expLaw_zero hπ]
    simp only [F', slope, sub_zero, zero_mul, add_zero, div_one]
    rw [mean_mul_left, mean_sum, Finset.sum_eq_zero, mul_zero]
    intro i hi
    rw [mean_sub, mean_ratio hπ (hp i hi).1 (hp i hi).2, mean_const hπ, sub_self]
  have hanti : AntitoneOn g (Set.Ico 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hg t ht').deriv, expLaw_fieldExp π (hy t ht')]
    exact second_deriv_nonpos (tilt_isLaw hπ _) hR (hrow t ht'.1 ht'.2)
      fun i b => slope (ratio (marg π i) (q i) b) t
  have hanti2 : AntitoneOn (fun t => Real.log (expZ π (fieldExp I R (marg π) q t)))
      (Set.Ico 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hG t ht').deriv, ← hg0]
    exact hanti h0s ht' ht'.1
  have h := hanti2 h0s ⟨hu0, hus⟩ hu0
  simpa only [hz, expZ_zero hπ, Real.log_one] using h

/-- Concavity of the logarithm on one segment. -/
theorem mul_log_le_log_interp {r u : ℝ} (hr : 0 < r) (h0 : 0 ≤ u) (h1 : u < 1) :
    u * Real.log r ≤ Real.log (1 - u + u * r) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hr)
    (sub_nonneg.2 h1.le) h0 (by ring)
  simpa using h

/-- The exponent has large mean under the second marginal. -/
theorem mul_bernKL_le {p q u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h0 : 0 ≤ u) (h1 : u < 1) :
    u * bernKL q p ≤ q * Real.log (1 - u + u * ratio p q true) +
      (1 - q) * Real.log (1 - u + u * ratio p q false) := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 < b →
      u * (a * Real.log (a / b)) ≤ a * Real.log (1 - u + u * (a / b)) := by
    intro a b ha hb
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    have := mul_le_mul_of_nonneg_left (mul_log_le_log_interp (div_pos ha' hb) h0 h1) ha
    linarith
  have h2 := key q p hq0 hp0
  have h3 := key (1 - q) (1 - p) (by linarith) (by linarith)
  simp only [ratio, ite_true, ite_false, Bool.false_eq_true, bernKL]
  linarith

end Setup

/-- Restricted field comparison. -/
theorem fieldComparison : FieldComparison := by
  intro V _ _ π ξ hπ hξ hac I R s hR hs0 hs1 hp hrow
  have key : ∀ u, 0 ≤ u → u < s →
      u * ∑ i ∈ I, bernKL (marg ξ i) (marg π i) ≤ R * kl ξ π := by
    intro u hu0 hus
    have hu1 := hus.trans_le hs1
    have h1 := log_expZ_fieldExp_nonpos hπ (fun i _ => marg_nonneg hξ i)
      (fun i _ => marg_le_one hξ i) hR hs1 hp hrow hu0 hus
    have h2 := mean_sub_log_le_kl hξ hπ hac (fieldExp I R (marg π) (marg ξ) u)
    have h3 : R⁻¹ * (u * ∑ i ∈ I, bernKL (marg ξ i) (marg π i)) ≤
        mean ξ (fieldExp I R (marg π) (marg ξ) u) := by
      unfold fieldExp
      rw [mean_mul_left, mean_sum, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (inv_nonneg.2 hR.le)
      rw [mean_fun hξ i fun b => Real.log (1 - u + u * ratio (marg π i) (marg ξ i) b)]
      exact mul_bernKL_le (hp i hi).1 (hp i hi).2 (marg_nonneg hξ i) (marg_le_one hξ i) hu0 hu1
    have h4 : R⁻¹ * (u * ∑ i ∈ I, bernKL (marg ξ i) (marg π i)) ≤ kl ξ π := by linarith
    rwa [inv_mul_le_iff₀ hR] at h4
  rcases le_or_gt (∑ i ∈ I, bernKL (marg ξ i) (marg π i)) 0 with hS | hS
  · have h0 := key 0 le_rfl hs0
    rw [zero_mul] at h0
    exact (mul_nonpos_of_nonneg_of_nonpos hs0.le hS).trans h0
  · rw [← le_div_iff₀ hS]
    refine le_of_forall_lt_imp_le_of_dense fun u hu => ?_
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [le_div_iff₀ hS]
      exact key u hu0 hu
    · have h0 := key 0 le_rfl hs0
      rw [zero_mul] at h0
      exact hu0.le.trans (div_nonneg h0 hS.le)

end CriticalMixing.Shared
