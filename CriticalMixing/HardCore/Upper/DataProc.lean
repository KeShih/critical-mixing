import CriticalMixing.HardCore.Upper.Density
import CriticalMixing.HardCore.Upper.SiteEnt

/-!
# Observations do not raise the expected update entropy: the bound (3.3)

The terms `log (ν / μ)` average to the same value before and after the observation, because the channel
does not depend on the law. The terms with pair sums compare by the log-sum inequality.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The record with the given three sets. -/
def recOf (j : Finset V × Finset V × Finset V) : Rec V := ⟨j.1, j.2.1, j.2.2⟩

/-- The factor of the probability of a record that does not depend on the configuration. -/
def wt (t r : ℝ) (j : Finset V × Finset V × Finset V) : ℝ :=
  bern t univ j.1 * (Real.exp r - 1) ^ j.2.2.card

theorem wt_nonneg {t r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hr : 0 ≤ r)
    (j : Finset V × Finset V × Finset V) : 0 ≤ wt t r j :=
  mul_nonneg (bern_nonneg h0 h1 _ _) (pow_nonneg (by linarith [Real.one_le_exp hr]) _)

theorem recE_eq_sum (ν : (V → Bool) → ℝ) (t r : ℝ) (f : Rec V → ℝ) :
    recE ν t r f = ∑ j, wt t r j * (mass ν r (recOf j) * f (recOf j)) := by
  rw [recE_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [sumOR, Finset.mul_sum, wt, recOf]
  exact Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun R _ => by ring

theorem sum_wt_lik (t r : ℝ) (X : V → Bool) : ∑ j, wt t r j * lik r (recOf j) X = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ S : Finset V, ∑ q : Finset V × Finset V, wt t r (S, q) * lik r (recOf (S, q)) X =
      bern t univ S := by
    intro S
    rw [Fintype.sum_prod_type, ← mul_one (bern t univ S), ← sumOR_lik r X S]
    simp only [sumOR, Finset.mul_sum, wt, recOf]
    exact Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun R _ => by ring
  simp only [h, sum_bern]

theorem mass_mul_siteEnt {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (Y : Rec V) (i : V) :
    mass ν r Y * siteEnt (post μ r Y) (post ν r Y) i =
      ∑ X, ν X * lik r Y X * (Real.log (ν X / μ X) -
        Real.log (pairS (fun X => ν X * lik r Y X) i X / pairS (fun X => μ X * lik r Y X) i X)) := by
  have nν : ∀ X, 0 ≤ ν X * lik r Y X := fun X => mul_nonneg (hν X) (lik_nonneg r Y X)
  have nμ : ∀ X, 0 ≤ μ X * lik r Y X := fun X => mul_nonneg (hμ X) (lik_nonneg r Y X)
  have hac : ∀ X, μ X * lik r Y X = 0 → ν X * lik r Y X = 0 := fun X h => by
    rcases mul_eq_zero.1 h with h0 | h0
    · rw [hs X h0, zero_mul]
    · rw [h0, mul_zero]
  rcases (mass_nonneg hν r Y).eq_or_lt with h0 | h0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => nν X).1 h0.symm
    rw [← h0, zero_mul]
    exact (Finset.sum_eq_zero fun X hX => by rw [hz X hX, zero_mul]).symm
  · have hm : 0 < mass μ r Y := by
      refine (mass_nonneg hμ r Y).lt_of_ne fun e => h0.ne' ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => nμ X).1 e.symm
      exact Finset.sum_eq_zero fun X hX => hac X (hz X hX)
    refine (siteEnt_scaled nμ nν hac h0 hm i).trans (Finset.sum_congr rfl fun X _ => ?_)
    rcases (nν X).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have hl : lik r Y X ≠ 0 := fun e => by rw [e, mul_zero] at h1; exact lt_irrefl _ h1
      rw [mul_div_mul_right _ _ hl]

/-- **The bound (3.3).** -/
theorem _root_.CriticalMixing.HardCoreUpper.dataProcessing : DataProcessing := by
  intro V _ _ ν μ hμ hν t r ht0 ht1 hr i
  have hs := hν.supp
  let νl : Finset V × Finset V × Finset V → (V → Bool) → ℝ := fun j X => ν X * lik r (recOf j) X
  let μl : Finset V × Finset V × Finset V → (V → Bool) → ℝ := fun j X => μ X * lik r (recOf j) X
  let b : Finset V × Finset V × Finset V → (V → Bool) → ℝ := fun j X =>
    Real.log (pairS (νl j) i X / pairS (μl j) i X)
  have nν : ∀ j X, 0 ≤ νl j X := fun j X => mul_nonneg (hν.nonneg X) (lik_nonneg r _ X)
  have nμ : ∀ j X, 0 ≤ μl j X := fun j X => mul_nonneg (hμ.nonneg X) (lik_nonneg r _ X)
  have hac : ∀ j X, μl j X = 0 → νl j X = 0 := fun j X h => by
    rcases mul_eq_zero.1 h with h0 | h0
    · simp only [νl, hs X h0, zero_mul]
    · simp only [νl, h0, mul_zero]
  have hL : recE ν t r (fun Y => siteEnt (post μ r Y) (post ν r Y) i) =
      ∑ X, ν X * Real.log (ν X / μ X) - ∑ j, wt t r j * ∑ X, νl j X * b j X := by
    rw [recE_eq_sum]
    simp only [mass_mul_siteEnt hμ.nonneg hν.nonneg hs, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    have e : ∀ j, wt t r j * (ν X * lik r (recOf j) X * Real.log (ν X / μ X)) =
        ν X * Real.log (ν X / μ X) * (wt t r j * lik r (recOf j) X) := fun j => by ring
    simp only [e, ← Finset.mul_sum, sum_wt_lik, mul_one]
  have hR : siteEnt μ ν i = ∑ X, ν X * Real.log (ν X / μ X) -
      ∑ X, ν X * Real.log (pairS ν i X / pairS μ i X) := by
    rw [siteEnt_eq hμ.nonneg hν.nonneg hs]
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hp : ∀ (p : (V → Bool) → ℝ) (X : V → Bool),
      ∑ j, wt t r j * pairS (fun X => p X * lik r (recOf j) X) i X = pairS p i X := by
    intro p X
    simp only [pairS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : ∀ j, wt t r j * (p (Function.update X i c) * lik r (recOf j) (Function.update X i c)) =
        p (Function.update X i c) * (wt t r j * lik r (recOf j) (Function.update X i c)) :=
      fun j => by ring
    simp only [e, ← Finset.mul_sum, sum_wt_lik, mul_one]
  have key : ∑ X, pairS ν i X * Real.log (pairS ν i X / pairS μ i X) ≤
      ∑ j, wt t r j * ∑ X, pairS (νl j) i X * b j X := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Finset V × Finset V × Finset V)))]
    refine Finset.sum_le_sum fun X _ => ?_
    have h := log_sum univ (wt t r) (fun j => pairS (νl j) i X) (fun j => pairS (μl j) i X)
      (fun j _ => wt_nonneg ht0 ht1 hr j) (fun j _ => pairS_nonneg (nν j) i X)
      (fun j _ => pairS_nonneg (nμ j) i X) fun j _ h0 => by
        have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => nμ j _).1 h0
        exact Finset.sum_eq_zero fun c hc => hac j _ (hz c hc)
    simp only [νl, μl, hp] at h
    exact h
  have e1 := sum_pairS_mul i ν (fun X => Real.log (pairS ν i X / pairS μ i X))
    fun X c => by simp only [pairS_update]
  have e2 : ∀ j, ∑ X, pairS (νl j) i X * b j X = 2 * ∑ X, νl j X * b j X := fun j =>
    sum_pairS_mul i (νl j) (b j) fun X c => by simp only [b, pairS_update]
  have e3 : ∑ j, wt t r j * (2 * ∑ X, νl j X * b j X) =
      2 * ∑ j, wt t r j * ∑ X, νl j X * b j X := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e2, e3] at key
  rw [e1] at key
  rw [hL, hR]
  linarith

end CriticalMixing.HardCoreUpper.Records
