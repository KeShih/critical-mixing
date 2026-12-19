import CriticalMixing.Shared.CompareBasic

/-!
# Tilts by external fields

Basic facts on `tilt π h`, the law proportional to `e ^ (h · X)` times `π`: it is a law with the support
of `π` (`tilt_isLaw`, `tilt_pos_iff`), tilts compose (`tilt_tilt`), and along a line `g + u h`

* the derivative of `log E_π e ^ ((g + u h) · X)` is `∑ j, h j * marg j` (`hasDerivAt_log_expZ_line`),
* the derivative of `marg i` is `∑ j, h j * covar i j` (`hasDerivAt_marg_line`), which also gives the
  second derivative `∑ i j, h i * h j * covar i j` (`hasDerivAt_sum_marg_line`).

`variance_lin` and `variance_lin_le` bound the variance of a linear function by covariance row sums.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] [DecidableEq V] {π : (V → Bool) → ℝ}

/-- The linear function `h · X` of the occupation indicators. -/
def lin (h : V → ℝ) (σ : V → Bool) : ℝ := ∑ i, h i * occ σ i

section Marginal

theorem occ_nonneg (σ : V → Bool) (i : V) : 0 ≤ occ σ i := by unfold occ; split_ifs <;> norm_num

theorem occ_le_one (σ : V → Bool) (i : V) : occ σ i ≤ 1 := by unfold occ; split_ifs <;> norm_num

theorem occ_mul_self (σ : V → Bool) (i : V) : occ σ i * occ σ i = occ σ i := by
  unfold occ; split_ifs <;> norm_num

theorem marg_nonneg (hπ : IsLaw π) (i : V) : 0 ≤ marg π i := mean_nonneg hπ fun σ => occ_nonneg σ i

theorem marg_le_one (hπ : IsLaw π) (i : V) : marg π i ≤ 1 := by
  have := mean_mono hπ (f := fun σ => occ σ i) (g := fun _ => 1) fun σ => occ_le_one σ i
  rwa [mean_const hπ] at this

/-- A function of one spin is affine in the occupation indicator. -/
theorem fun_eq_occ (φ : Bool → ℝ) (σ : V → Bool) (i : V) :
    φ (σ i) = φ false + (φ true - φ false) * occ σ i := by
  unfold occ; cases σ i <;> simp

/-- The mean of a function of one spin. -/
theorem mean_fun (hπ : IsLaw π) (i : V) (φ : Bool → ℝ) :
    mean π (fun σ => φ (σ i)) = marg π i * φ true + (1 - marg π i) * φ false := by
  simp_rw [fun_eq_occ φ]
  rw [mean_add, mean_const hπ, mean_mul_left]
  change _ + _ * marg π i = _
  ring

theorem covar_comm (π : (V → Bool) → ℝ) (i j : V) : covar π i j = covar π j i := by
  unfold covar
  simp_rw [mul_comm (occ _ i), mul_comm (marg π i)]

theorem covar_self (π : (V → Bool) → ℝ) (i : V) : covar π i i = marg π i * (1 - marg π i) := by
  unfold covar
  simp_rw [occ_mul_self]
  change marg π i - _ = _
  ring

theorem mean_lin (π : (V → Bool) → ℝ) (h : V → ℝ) : mean π (lin h) = ∑ i, h i * marg π i := by
  unfold lin
  rw [mean_sum]
  simp_rw [mean_mul_left]
  rfl

/-- The variance of a linear function. -/
theorem variance_lin (hπ : IsLaw π) (I : Finset V) (c : ℝ) (a : V → ℝ) :
    variance π (fun σ => c + ∑ i ∈ I, a i * occ σ i) =
      ∑ i ∈ I, ∑ j ∈ I, a i * a j * covar π i j := by
  have hm : mean π (fun σ => c + ∑ i ∈ I, a i * occ σ i) = c + ∑ i ∈ I, a i * marg π i := by
    rw [mean_add, mean_const hπ, mean_sum]
    simp_rw [mean_mul_left]
    rfl
  have hv : variance π (fun σ => c + ∑ i ∈ I, a i * occ σ i) =
      variance π (fun σ => ∑ i ∈ I, a i * occ σ i) := by
    have hm' : mean π (fun σ => ∑ i ∈ I, a i * occ σ i) = ∑ i ∈ I, a i * marg π i := by
      rw [mean_sum]
      simp_rw [mean_mul_left]
      rfl
    unfold variance
    rw [hm, hm']
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hm' : mean π (fun σ => ∑ i ∈ I, a i * occ σ i) = ∑ i ∈ I, a i * marg π i := by
    rw [mean_sum]
    simp_rw [mean_mul_left]
    rfl
  rw [hv, variance_eq hπ, hm']
  simp_rw [Finset.sum_mul_sum]
  rw [mean_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : mean π (fun σ => a i * occ σ i * (a j * occ σ j)) =
      a i * a j * mean π (fun σ => occ σ i * occ σ j) := by
    rw [← mean_mul_left]
    exact congrArg _ (funext fun σ => by ring)
  rw [e]
  unfold covar
  ring

/-- Absolute covariance row sums on `I` bound the variance of a linear function on `I`. -/
theorem variance_lin_le (hπ : IsLaw π) {I : Finset V} {R : ℝ}
    (hR : ∀ i ∈ I, ∑ j ∈ I, |covar π i j| ≤ R * covar π i i) (c : ℝ) (a : V → ℝ) :
    variance π (fun σ => c + ∑ i ∈ I, a i * occ σ i) ≤ R * ∑ i ∈ I, a i ^ 2 * covar π i i := by
  rw [variance_lin hπ]
  have h1 : ∑ i ∈ I, ∑ j ∈ I, a i * a j * covar π i j ≤
      ∑ i ∈ I, ∑ j ∈ I, (a i ^ 2 * |covar π i j| / 2 + a j ^ 2 * |covar π j i| / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [covar_comm π j i]
    have h2 : a i * a j * covar π i j ≤ |a i * a j| * |covar π i j| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |a i * a j| ≤ (a i ^ 2 + a j ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a i - a j), sq_nonneg (a i + a j)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (covar π i j))]
  refine h1.trans (le_of_eq_of_le (b := ∑ i ∈ I, a i ^ 2 * ∑ j ∈ I, |covar π i j|) ?_ ?_)
  · simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => a j ^ 2 * |covar π j i| / 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    nlinarith [mul_le_mul_of_nonneg_left (hR i hi) (sq_nonneg (a i))]

end Marginal

section Tilt

theorem tilt_eq (π : (V → Bool) → ℝ) (h : V → ℝ) : tilt π h = expLaw π (lin h) := rfl

theorem tilt_isLaw (hπ : IsLaw π) (h : V → ℝ) : IsLaw (tilt π h) := expLaw_isLaw hπ _

/-- A tilt keeps the support. -/
theorem tilt_pos_iff (hπ : IsLaw π) (h : V → ℝ) (σ : V → Bool) : 0 < tilt π h σ ↔ 0 < π σ :=
  expLaw_pos_iff hπ (lin h) σ

theorem tilt_eq_zero_iff (hπ : IsLaw π) (h : V → ℝ) (σ : V → Bool) : tilt π h σ = 0 ↔ π σ = 0 :=
  expLaw_eq_zero_iff hπ (lin h) σ

theorem tilt_zero (hπ : IsLaw π) : tilt π (fun _ => 0) = π := by
  have e : lin (V := V) (fun _ => 0) = fun _ => 0 := funext fun σ => by simp [lin]
  rw [tilt_eq, e, expLaw_zero hπ]

theorem tilt_tilt (hπ : IsLaw π) (g h : V → ℝ) :
    tilt (tilt π g) h = tilt π (fun i => g i + h i) := by
  have e : lin (fun i => g i + h i) = fun σ => lin g σ + lin h σ := funext fun σ => by
    simp only [lin, add_mul, Finset.sum_add_distrib]
  rw [tilt_eq, tilt_eq, tilt_eq, expLaw_expLaw hπ, e]

theorem hasDerivAt_lin_line (g h : V → ℝ) (u : ℝ) (σ : V → Bool) :
    HasDerivAt (fun t => lin (fun i => g i + t * h i) σ) (lin h σ) u := by
  have e : (fun t => lin (fun i => g i + t * h i) σ) = fun t => lin g σ + t * lin h σ := by
    funext t
    simp only [lin, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  simpa using ((hasDerivAt_id u).mul_const (lin h σ)).const_add (lin g σ)

/-- First derivative of the log partition function along a line of fields. -/
theorem hasDerivAt_log_expZ_line (hπ : IsLaw π) (g h : V → ℝ) (u : ℝ) :
    HasDerivAt (fun t => Real.log (expZ π (lin fun i => g i + t * h i)))
      (∑ i, h i * marg (tilt π fun i => g i + u * h i) i) u := by
  rw [← mean_lin, tilt_eq]
  exact hasDerivAt_log_expZ hπ (hasDerivAt_lin_line g h u)

/-- The derivative of a marginal along a line of fields. -/
theorem hasDerivAt_marg_line (hπ : IsLaw π) (g h : V → ℝ) (u : ℝ) (i : V) :
    HasDerivAt (fun t => marg (tilt π fun i => g i + t * h i) i)
      (∑ j, h j * covar (tilt π fun i => g i + u * h i) i j) u := by
  have := hasDerivAt_mean_expLaw (G := fun _ σ => occ σ i) (G' := fun _ => 0) hπ
    (hasDerivAt_lin_line g h u) fun σ => hasDerivAt_const u (occ σ i)
  refine this.congr_deriv ?_
  rw [← tilt_eq, mean_const (tilt_isLaw hπ _), mean_lin, zero_add]
  have e : mean (tilt π fun i => g i + u * h i) (fun σ => occ σ i * lin h σ) =
      ∑ j, h j * mean (tilt π fun i => g i + u * h i) (fun σ => occ σ i * occ σ j) := by
    simp_rw [← mean_mul_left]
    rw [← mean_sum]
    refine congrArg _ (funext fun σ => ?_)
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold covar
  change _ - marg _ i * _ = _
  ring

/-- Second derivative of the log partition function along a line of fields. -/
theorem hasDerivAt_sum_marg_line (hπ : IsLaw π) (g h : V → ℝ) (u : ℝ) :
    HasDerivAt (fun t => ∑ i, h i * marg (tilt π fun i => g i + t * h i) i)
      (∑ i, ∑ j, h i * h j * covar (tilt π fun i => g i + u * h i) i j) u := by
  refine (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_marg_line hπ g h u i).const_mul (h i)).congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Tilt

end CriticalMixing.Shared
