import CriticalMixing.HardCore.Upper.Reveal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The derivative of the remaining entropy in the report parameter

Here the posterior itself changes with `r`, so the entropy of the record is differentiated term by term.
The occupied part of the mass at `i` is the mass of the record with `i` reported, and a summation by
parts over the reported set gives the one-site cost `q log (q / p) - q + p`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The occupied part of the mass is the mass after one more report. -/
theorem massOn_eq_report (p : (V → Bool) → ℝ) (r : ℝ) (S O R : Finset V) (i : V) :
    massOn p r ⟨S, O, R⟩ i = mass p r ⟨S, O, insert i R⟩ := by
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [lik, Compat, Finset.forall_mem_insert]
  by_cases h : X i = true <;> simp [h]

theorem hasDerivAt_mass (p : (V → Bool) → ℝ) (Y : Rec V) (r : ℝ) :
    HasDerivAt (fun s => mass p s Y) (-∑ i, massOn p r Y i) r := by
  have h : ∀ X, HasDerivAt (fun s => p X * lik s Y X)
      (-∑ i, if X i = true then p X * lik r Y X else 0) r := by
    intro X
    have hsum : (∑ i, if X i = true then p X * lik r Y X else 0) =
        (univ.filter fun v => X v = true).card * (p X * lik r Y X) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    by_cases hc : Compat Y X
    · simp only [lik, ite_eq_left hc]
      refine ((((hasDerivAt_id' r).fun_neg.mul_const _).exp).const_mul (p X)).congr_deriv ?_
      ring
    · simp only [lik, ite_eq_right hc, mul_zero, neg_zero]
      exact hasDerivAt_const r 0
  refine (HasDerivAt.fun_sum fun X _ => h X).congr_deriv ?_
  simp only [massOn]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]

theorem mass_zero_all {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) {r : ℝ} {Y : Rec V}
    (h : mass p r Y = 0) (s : ℝ) : mass p s Y = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun X _ => mul_nonneg (hp X) (lik_nonneg r Y X)).1 h
  refine Finset.sum_eq_zero fun X hX => ?_
  have := hz X hX
  by_cases hc : Compat Y X
  · rw [lik, ite_eq_left hc] at this
    rw [(mul_eq_zero.1 this).resolve_right (Real.exp_ne_zero _), zero_mul]
  · rw [lik, ite_eq_right hc, mul_zero]

theorem massOn_le_mass {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (r : ℝ) (Y : Rec V) (i : V) :
    massOn p r Y i ≤ mass p r Y := by
  rw [← massOn_add_massOff p r Y i]
  linarith [massOff_nonneg hp r Y i]

/-- The derivative of one term of the entropy of the record. -/
theorem hasDerivAt_term {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (Y : Rec V) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun s => (Real.exp s - 1) ^ k *
        (mass ν s Y * Real.log (mass ν s Y / mass μ s Y)))
      (k * (Real.exp r - 1) ^ (k - 1) * Real.exp r *
          (mass ν r Y * Real.log (mass ν r Y / mass μ r Y)) +
        (Real.exp r - 1) ^ k * (-(∑ i, massOn ν r Y i) * Real.log (mass ν r Y / mass μ r Y) -
          (∑ i, massOn ν r Y i) + mass ν r Y * (∑ i, massOn μ r Y i) / mass μ r Y)) r := by
  by_cases h0 : mass ν r Y = 0
  · have hz : ∀ s, mass ν s Y = 0 := mass_zero_all hν h0
    have hon : ∀ i, massOn ν r Y i = 0 := fun i =>
      le_antisymm ((massOn_le_mass hν r Y i).trans h0.le) (massOn_nonneg hν r Y i)
    simp only [hz, hon, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero, add_zero,
      zero_div]
    exact hasDerivAt_const r 0
  · have hm : mass μ r Y ≠ 0 := fun h => h0 (mass_abs hμ hs r Y h)
    have d1 := hasDerivAt_mass ν Y r
    have d2 := hasDerivAt_mass μ Y r
    have d3 := (d1.fun_div d2 hm).log (div_ne_zero h0 hm)
    have d4 := ((Real.hasDerivAt_exp r).sub_const 1).fun_pow k
    refine (d4.fun_mul (d1.fun_mul d3)).congr_deriv ?_
    field_simp
    ring

/-- Summation by parts over the reported set. -/
theorem sum_report_parts (x : ℝ) (g : Finset V → ℝ) :
    ∑ R : Finset V, ∑ i, x ^ R.card * g (insert i R) =
      ∑ R : Finset V, (R.card : ℝ) * x ^ (R.card - 1) * (x + 1) * g R := by
  have e : ∀ R : Finset V, (R.card : ℝ) * x ^ (R.card - 1) * (x + 1) * g R =
      ∑ i, if i ∈ R then x ^ (R.card - 1) * (x + 1) * g R else 0 := fun R => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  simp only [e]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_split i, sum_split i]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hi : i ∉ R := notMem_of_mem_split hR
  rw [ite_eq_right hi, ite_eq_left (Finset.mem_insert_self i R), Finset.insert_idem,
    Finset.card_insert_of_notMem hi, Nat.add_sub_cancel, pow_succ]
  ring

/-- The one-site report cost in terms of masses. -/
theorem mass_mul_reportCost {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (Y : Rec V) (i : V) :
    mass ν r Y * (occ (post ν r Y) i * Real.log (occ (post ν r Y) i / occ (post μ r Y) i) -
        occ (post ν r Y) i + occ (post μ r Y) i) =
      massOn ν r Y i * Real.log (massOn ν r Y i / massOn μ r Y i) -
        massOn ν r Y i * Real.log (mass ν r Y / mass μ r Y) - massOn ν r Y i +
          mass ν r Y * massOn μ r Y i / mass μ r Y := by
  by_cases h0 : mass ν r Y = 0
  · have hon : massOn ν r Y i = 0 :=
      le_antisymm ((massOn_le_mass hν r Y i).trans h0.le) (massOn_nonneg hν r Y i)
    simp [h0, hon]
  · have hm : mass μ r Y ≠ 0 := fun h => h0 (mass_abs hμ hs r Y h)
    rw [occ_post, occ_post]
    by_cases h1 : massOn ν r Y i = 0
    · rw [h1]; simp; field_simp
    · have h2 : massOn μ r Y i ≠ 0 := fun h => h1 (massOn_abs hμ hs r Y i h)
      have e : massOn ν r Y i / mass ν r Y / (massOn μ r Y i / mass μ r Y) =
          massOn ν r Y i / massOn μ r Y i / (mass ν r Y / mass μ r Y) := by field_simp
      rw [e, Real.log_div (div_ne_zero h1 h2) (div_ne_zero h0 hm)]
      field_simp

/-- The derivative of the entropy of the record in `r`, for a fixed revealed set. -/
theorem hasDerivAt_recKL {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (S : Finset V) (r : ℝ) :
    HasDerivAt (fun s => recKL ν μ s S) (sumOR r S fun Y => mass ν r Y *
      ∑ i, (occ (post ν r Y) i * Real.log (occ (post ν r Y) i / occ (post μ r Y) i) -
        occ (post ν r Y) i + occ (post μ r Y) i)) r := by
  refine (HasDerivAt.fun_sum fun O _ => HasDerivAt.fun_sum fun R _ =>
    hasDerivAt_term hμ hν hs ⟨S, O, R⟩ R.card r).congr_deriv ?_
  refine Finset.sum_congr rfl fun O _ => ?_
  let L : Finset V → ℝ := fun R =>
    mass ν r ⟨S, O, R⟩ * Real.log (mass ν r ⟨S, O, R⟩ / mass μ r ⟨S, O, R⟩)
  have h := sum_report_parts (Real.exp r - 1) L
  simp only [sub_add_cancel] at h
  rw [Finset.sum_add_distrib]
  rw [show (∑ R : Finset V, (R.card : ℝ) * (Real.exp r - 1) ^ (R.card - 1) * Real.exp r *
      (mass ν r ⟨S, O, R⟩ * Real.log (mass ν r ⟨S, O, R⟩ / mass μ r ⟨S, O, R⟩))) =
        ∑ R : Finset V, ∑ i, (Real.exp r - 1) ^ R.card * L (insert i R) from h.symm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  beta_reduce
  have hc : mass ν r ⟨S, O, R⟩ * ∑ i, (occ (post ν r ⟨S, O, R⟩) i *
      Real.log (occ (post ν r ⟨S, O, R⟩) i / occ (post μ r ⟨S, O, R⟩) i) -
        occ (post ν r ⟨S, O, R⟩) i + occ (post μ r ⟨S, O, R⟩) i) =
      ∑ i, (massOn ν r ⟨S, O, R⟩ i *
        Real.log (massOn ν r ⟨S, O, R⟩ i / massOn μ r ⟨S, O, R⟩ i) -
          massOn ν r ⟨S, O, R⟩ i * Real.log (mass ν r ⟨S, O, R⟩ / mass μ r ⟨S, O, R⟩) -
            massOn ν r ⟨S, O, R⟩ i + mass ν r ⟨S, O, R⟩ * massOn μ r ⟨S, O, R⟩ i /
              mass μ r ⟨S, O, R⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mass_mul_reportCost hμ hν hs r ⟨S, O, R⟩ i
  have e2 : ∀ (a b : V → ℝ) (Λ M M' : ℝ), -(∑ i, a i) * Λ - ∑ i, a i + M * (∑ i, b i) / M' =
      ∑ i, (-a i * Λ - a i + M * b i / M') := fun a b Λ M M' => by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hc, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L, ← massOn_eq_report]
  ring

/-- The partial derivative in the report parameter. -/
theorem _root_.CriticalMixing.HardCoreUpper.reportDerivative : ReportDerivative := by
  intro V _ _ ν μ hμ hν t r _ _ _
  have hs := hν.supp
  simp only [Frem_eq hμ.nonneg hν.nonneg hs]
  refine ((HasDerivAt.fun_sum fun S _ => (hasDerivAt_recKL hμ.nonneg hν.nonneg hs S r).const_mul
    (bern t univ S)).const_sub _).congr_deriv ?_
  rw [recE_eq]

end CriticalMixing.HardCoreUpper.Records
