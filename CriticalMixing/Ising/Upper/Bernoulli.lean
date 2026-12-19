import CriticalMixing.Ising.Upper.Setup
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Averages over a random pinned set

`bern ρ S` is a probability distribution in `S`, and the derivative in `ρ` of an average is the
expected change when a site is added.
-/

noncomputable section

open Finset

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem bern_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (S : Finset V) : 0 ≤ bern ρ S :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

theorem sum_bern (ρ : ℝ) : ∑ S : Finset V, bern ρ S = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow ρ (1 - ρ) (univ : Finset V)
  rw [Finset.powerset_univ] at h
  simp only [bern, Finset.card_compl]
  simpa using h

theorem sum_bern_zero (f : Finset V → ℝ) : ∑ S, bern 0 S * f S = f ∅ := by
  rw [Finset.sum_eq_single ∅]
  · simp [bern]
  · intro S _ h
    simp [bern, Finset.card_eq_zero, h]
  · simp

theorem sum_bern_one (f : Finset V → ℝ) : ∑ S, bern 1 S * f S = f univ := by
  rw [Finset.sum_eq_single univ]
  · simp [bern]
  · intro S _ h
    have : Sᶜ.card ≠ 0 := by rwa [Ne, Finset.card_eq_zero, Finset.compl_eq_empty_iff]
    simp [bern, this]
  · simp

/-- Adding a site to the complement and removing one from the set are inverse operations. -/
theorem sum_insert_swap (F : Finset V → V → ℝ) :
    ∑ S : Finset V, ∑ i ∈ S, F S i = ∑ S : Finset V, ∑ i ∈ Sᶜ, F (insert i S) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h; simp
  · rintro ⟨S, i⟩ h; simp
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [Finset.insert_erase h]
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_compl] at h
    simp [Finset.erase_insert h]
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [Finset.insert_erase h]

/-- The derivative in the density of an average over the pinned set. -/
theorem hasDerivAt_sum_bern (f : Finset V → ℝ) (ρ : ℝ) :
    HasDerivAt (fun ρ => ∑ S, bern ρ S * f S)
      (∑ S : Finset V, ∑ i ∈ Sᶜ, ρ ^ S.card * (1 - ρ) ^ (Sᶜ.card - 1) * (f (insert i S) - f S))
      ρ := by
  have h1 : ∀ S : Finset V, HasDerivAt (fun ρ => bern ρ S * f S)
      ((∑ _i ∈ S, ρ ^ (S.card - 1) * (1 - ρ) ^ Sᶜ.card * f S) -
        ∑ _i ∈ Sᶜ, ρ ^ S.card * (1 - ρ) ^ (Sᶜ.card - 1) * f S) ρ := by
    intro S
    have := ((hasDerivAt_pow S.card ρ).mul
      (((hasDerivAt_id ρ).const_sub 1).pow Sᶜ.card)).mul_const (f S)
    refine this.congr_deriv ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    simp only [id, Pi.pow_apply]; ring
  refine (HasDerivAt.fun_sum fun S _ => h1 S).congr_deriv ?_
  rw [Finset.sum_sub_distrib,
    sum_insert_swap fun S _ => ρ ^ (S.card - 1) * (1 - ρ) ^ Sᶜ.card * f S, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ∉ S := Finset.mem_compl.1 hi
  have e : (insert i S)ᶜ.card = Sᶜ.card - 1 := by
    rw [Finset.compl_insert, Finset.card_erase_of_mem hi]
  rw [Finset.card_insert_of_notMem hi', Nat.add_sub_cancel, e]; ring

/-- The derivative formula multiplied by the probability of being free. -/
theorem one_sub_mul_deriv_bern (f : Finset V → ℝ) (ρ : ℝ) :
    (1 - ρ) * ∑ S : Finset V, ∑ i ∈ Sᶜ,
        ρ ^ S.card * (1 - ρ) ^ (Sᶜ.card - 1) * (f (insert i S) - f S) =
      ∑ S, bern ρ S * ∑ i ∈ Sᶜ, (f (insert i S) - f S) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (1 - ρ) ^ Sᶜ.card = (1 - ρ) ^ (Sᶜ.card - 1) * (1 - ρ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, hi⟩)]
  rw [bern, this]; ring

end CriticalMixing.IsingUpper
