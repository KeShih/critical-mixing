import CriticalMixing.HardCore.Upper.Entropy.Scalar
import CriticalMixing.HardCore.Upper.Entropy.Site
import CriticalMixing.Shared.CompareTilt

/-!
# The bound (5.2) for the sites whose probability grows by a large factor

`log_laplace_le` bounds `log E e^{h · X}` by `∑ ℓ_i (e^{h_i} - 1)` for `h ≥ 0`, since the derivative of
the left side along `s h` is `∑ h_i p_i^{(s h)} ≤ ∑ h_i ℓ_i e^{s h_i}`. The variational inequality with
`h_i = log (q_i / ℓ_i)` on the large sites then gives (5.2).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem log_laplace_le (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {h : V → ℝ}
    (hh : ∀ v, 0 ≤ h v) :
    Real.log (Shared.expZ (hc G ℓ) (Shared.lin h)) ≤ ∑ i, ℓ i * (Real.exp (h i) - 1) := by
  have hL := hc_isLaw G hℓ
  let φ : ℝ → ℝ := fun s => Real.log (Shared.expZ (hc G ℓ) (Shared.lin fun i => 0 + s * h i)) -
    ∑ i, ℓ i * (Real.exp (s * h i) - 1)
  have hd : ∀ s, HasDerivAt φ (∑ i, h i * occ (Shared.tilt (hc G ℓ) fun i => 0 + s * h i) i -
      ∑ i, ℓ i * (Real.exp (s * h i) * h i)) s := by
    intro s
    refine (Shared.hasDerivAt_log_expZ_line hL (fun _ => 0) h s).sub
      (HasDerivAt.fun_sum fun i _ => ?_)
    have := ((hasDerivAt_id s).mul_const (h i)).exp.sub_const 1
    simpa using this.const_mul (ℓ i)
  have hle : ∀ s, ∑ i, h i * occ (Shared.tilt (hc G ℓ) fun i => 0 + s * h i) i -
      ∑ i, ℓ i * (Real.exp (s * h i) * h i) ≤ 0 := by
    intro s
    rw [sub_nonpos]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tilt_hc G hℓ]
    have h1 := occ_le G (fld_nonneg hℓ fun i => 0 + s * h i) i
    simp only [fld, zero_add] at h1
    simp only [zero_add]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hh i)]
  have hanti : Antitone φ := by
    refine antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt) fun s => ?_
    rw [(hd s).deriv]; exact hle s
  have h01 := hanti (zero_le_one (α := ℝ))
  have e0 : φ 0 = 0 := by
    have e : Shared.lin (V := V) (fun _ => 0) = fun _ => 0 := funext fun σ => by simp [Shared.lin]
    simp [φ, e, Shared.expZ_zero hL]
  have e1 : φ 1 = Real.log (Shared.expZ (hc G ℓ) (Shared.lin h)) -
      ∑ i, ℓ i * (Real.exp (h i) - 1) := by simp [φ]
  rw [e0, e1] at h01
  linarith

/-- The entropy cost of raising the occupation probabilities on a set. -/
theorem sum_large_le_kl (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {ξ : (V → Bool) → ℝ} (hξ : SubLaw (hcW G ℓ) ξ) (I : Finset V) {h : V → ℝ}
    (hh : ∀ i ∈ I, 0 ≤ h i) :
    ∑ i ∈ I, (occ ξ i * h i - ℓ i * (Real.exp (h i) - 1)) ≤ kl ξ (hc G ℓ) := by
  have h1 := Shared.mean_sub_log_le_kl hξ.toIsLaw (hc_isLaw G hℓ) (hξ.ac hℓ)
    (Shared.lin fun i => if i ∈ I then h i else 0)
  have h2 := log_laplace_le G hℓ (h := fun i => if i ∈ I then h i else 0)
    (fun i => by split_ifs with hi <;> [exact hh i hi; exact le_rfl])
  rw [Shared.mean_lin] at h1
  have e1 : ∑ i, (if i ∈ I then h i else 0) * occ ξ i = ∑ i ∈ I, occ ξ i * h i := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ i, ℓ i * (Real.exp (if i ∈ I then h i else 0) - 1) =
      ∑ i ∈ I, ℓ i * (Real.exp (h i) - 1) := by
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · intro i _ hi; simp [hi]
  rw [e2] at h2
  rw [Finset.sum_sub_distrib]
  linarith [e1.symm.le, e1.le]

/-- The constants in (5.2) can be read off from the comparison `c ℓ ≤ p ≤ ℓ`. -/
theorem large_of_comparable (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {ξ : (V → Bool) → ℝ} (hξ : SubLaw (hcW G ℓ) ξ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcp : ∀ v, c * ℓ v ≤ occ (hc G ℓ) v) {B : ℝ} (hB : Real.exp 2 / c ≤ B) :
    ∑ i with B * occ (hc G ℓ) i < occ ξ i,
      (berKL (occ ξ i) (occ (hc G ℓ) i) + |occ ξ i - occ (hc G ℓ) i|) ≤
        (4 + Real.log (1 / c)) * kl ξ (hc G ℓ) := by
  set p := occ (hc G ℓ)
  set q := occ ξ
  have hlog : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
  have hπ := hc_isLaw G hℓ
  have key : ∀ i, B * p i < q i → berKL (q i) (p i) + |q i - p i| ≤
      (4 + Real.log (1 / c)) * (q i * Real.log (q i / ℓ i) -
        ℓ i * (Real.exp (Real.log (q i / ℓ i)) - 1)) ∧ 0 ≤ Real.log (q i / ℓ i) := by
    intro i hi
    have hp0 : 0 ≤ p i := ent_occ_nonneg hπ i
    have hp : 0 < p i := by
      refine hp0.lt_of_ne fun h => ?_
      have : q i = 0 := occ_ac hπ (hξ.ac hℓ) i h.symm
      rw [this, ← h] at hi; simp at hi
    have hpl : p i ≤ ℓ i := occ_le G hℓ i
    have hcp' : c * ℓ i ≤ p i := hcp i
    refine large_bound (Shared.marg_le_one hξ.toIsLaw i) (ent_occ_lt_one G hℓ i) hc0 hc1 hp
      (hp.trans_le hpl) hcp' hpl ?_
    have h1 : Real.exp 2 * ℓ i ≤ B * p i := by
      have h2 := mul_le_mul_of_nonneg_right hB hp0
      have h3 : Real.exp 2 / c * p i ≥ Real.exp 2 / c * (c * ℓ i) :=
        mul_le_mul_of_nonneg_left hcp' (by positivity)
      have h4 : Real.exp 2 / c * (c * ℓ i) = Real.exp 2 * ℓ i := by field_simp
      linarith
    linarith
  calc _ ≤ ∑ i with B * p i < q i, (4 + Real.log (1 / c)) * (q i * Real.log (q i / ℓ i) -
        ℓ i * (Real.exp (Real.log (q i / ℓ i)) - 1)) :=
        Finset.sum_le_sum fun i hi => (key i (Finset.mem_filter.1 hi).2).1
    _ = (4 + Real.log (1 / c)) * ∑ i with B * p i < q i, (q i * Real.log (q i / ℓ i) -
        ℓ i * (Real.exp (Real.log (q i / ℓ i)) - 1)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_large_le_kl G hℓ hξ _ fun i hi =>
        (key i (Finset.mem_filter.1 hi).2).2) (by linarith)

/-- **The bound (5.2)**, from the comparison of marginals with activities. -/
theorem largeMarginals (h : MarginalBounds) : LargeMarginals := by
  obtain ⟨c, C, hc, _, h⟩ := h
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hc1 : c' ≤ 1 := min_le_right _ _
  have hlog : 0 ≤ Real.log (1 / c') := Real.log_nonneg (by rw [le_div_iff₀ hc']; linarith)
  refine ⟨Real.exp 2 / c', 4 + Real.log (1 / c'), ?_, by linarith, ?_⟩
  · have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [lt_div_iff₀ hc']; linarith
  · intro V _ _ G d ℓ ξ hS hξ
    refine large_of_comparable G hS.nonneg hξ hc' hc1 (fun v => ?_) le_rfl
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hS.nonneg v)).trans
      (h V G d ℓ (hS.weaken (by linarith [Real.add_one_le_exp (1 : ℝ)])) v).1

end CriticalMixing.HardCoreUpper
