import CriticalMixing.Ising.Upper.Interfaces
import CriticalMixing.Ising.Upper.LogPartition
import CriticalMixing.Shared.Compare

/-!
# Lemma 2.1 from the mean response alone

`Shared.CubicResponse` turns the bound `|π_a X_i - π X_i| ≤ C ‖a‖_∞ ^ (1/3)` into the entropy bound for
the large mean differences. So the first part of `MarginalMeans` follows from the second one. This file
translates between spins and occupation indicators: `spin = 2 X - 1`, and a field `h` for the
indicators is the field `h / 2` for the spins.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem occ_eq (σ : V → Bool) (i : V) : Shared.occ σ i = (1 + spin (σ i)) / 2 := by
  unfold Shared.occ spin; split_ifs <;> norm_num

theorem marg_eq {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) :
    Shared.marg p i = (1 + smean p i) / 2 := by
  unfold Shared.marg mean
  have h : ∀ σ, p σ * Shared.occ σ i = p σ * (1 / 2) + p σ * spin (σ i) * (1 / 2) := fun σ => by
    rw [occ_eq]; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp.sum_eq_one]
  change _ + smean p i * _ = _
  ring

/-- A tilt of the occupation indicators by `h` is the field `h / 2` on the spins. -/
theorem shared_tilt_critLaw [Interaction] (Δ : ℕ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool)
    (h : V → ℝ) :
    Shared.tilt (critLaw Δ G S τ 0) h = critLaw Δ G S τ fun i => h i / 2 := by
  have e1 := tilt_critLaw Δ G S τ (fun i => h i / 2) 1
  simp only [one_mul] at e1
  rw [← e1]
  have e2 : ∀ σ : V → Bool, Real.exp (∑ i, h i * Shared.occ σ i) =
      Real.exp (1 * lin (fun i => h i / 2) σ) * Real.exp (∑ i, h i / 2) := fun σ => by
    rw [← Real.exp_add, one_mul, lin, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [occ_eq]; ring
  have hc : Real.exp (∑ i, h i / 2) ≠ 0 := (Real.exp_pos _).ne'
  funext σ
  unfold Shared.tilt gibbs tilt mgf
  simp_rw [e2, ← mul_assoc]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hc]

/-- **Lemma 2.1** follows from the mean response and the cubic response lemma. -/
theorem marginalMeans_of [Interaction] (hm : MeanResponse) (hc : Shared.CubicResponse) : MarginalMeans := by
  obtain ⟨C, hC, hm⟩ := hm
  set K := C + 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨C + 256 * (3 * K / 4) ^ 3, by positivity, fun V _ _ G Δ hΔ hG S τ => ⟨?_, ?_⟩⟩
  · intro ξ hξ hsupp ε hε
    set π := critLaw Δ G S τ 0 with hπ
    have hπl : IsLaw π := critLaw_isLaw
    have h0 : ∀ σ, π σ = 0 → ξ σ = 0 := fun σ h => hsupp σ fun h' => (pinLaw_pos h').ne' h
    have hD := kl_nonneg' hξ hπl h0
    have hdiff : ∀ i, Shared.marg ξ i - Shared.marg π i = (smean ξ i - smean π i) / 2 := fun i => by
      rw [marg_eq hξ, marg_eq hπl]; ring
    have key := (hc V π ξ hπl hξ h0 univ (fun _ => 1) K hK0 (fun _ _ => one_pos) ?_ ?_).2 (ε / 2)
      (by positivity)
    · simp only [hdiff, mul_one, div_one] at key
      have e : (univ.filter fun i => ε / 2 < |(smean ξ i - smean π i) / 2|) =
          univ.filter fun i => ε < |smean ξ i - smean π i| := by
        refine Finset.filter_congr fun i _ => ?_
        rw [abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos]
      rw [e] at key
      have e2 : ∑ i with ε < |smean ξ i - smean π i|, (smean ξ i - smean π i) ^ 2 =
          4 * ∑ i with ε < |smean ξ i - smean π i|, ((smean ξ i - smean π i) / 2) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2]
      calc 4 * ∑ i with ε < |smean ξ i - smean π i|, ((smean ξ i - smean π i) / 2) ^ 2
          ≤ 4 * (16 * (3 * K / 4) ^ 3 * kl ξ π / (ε / 2) ^ 2) := by linarith
        _ = 256 * (3 * K / 4) ^ 3 * kl ξ π / ε ^ 2 := by field_simp; ring
        _ ≤ (C + 256 * (3 * K / 4) ^ 3) * kl ξ π / ε ^ 2 := by
            gcongr; linarith
    · intro i _
      rw [hdiff, abs_div, abs_two]
      have h1 : |smean ξ i - smean π i| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_smean_le_one hξ i, abs_smean_le_one hπl i])
      linarith
    · intro h b hb _ hh _ i _
      rw [hπ, shared_tilt_critLaw, marg_eq critLaw_isLaw, marg_eq critLaw_isLaw]
      have h1 := hm V G Δ hΔ hG S τ (fun i => h i / 2) b (fun j => by
        rw [abs_div, abs_two]; linarith [hh j, abs_nonneg (h j)]) i
      have h2 : (1 + smean (critLaw Δ G S τ fun i => h i / 2) i) / 2 -
          (1 + smean (critLaw Δ G S τ 0) i) / 2 =
          (smean (critLaw Δ G S τ fun i => h i / 2) i - smean (critLaw Δ G S τ 0) i) / 2 := by ring
      have h3 : 0 ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb _
      rw [h2, abs_div, abs_two, mul_one]
      nlinarith [mul_nonneg hC.le h3]
  · intro a s ha i
    refine (hm V G Δ hΔ hG S τ a s ha i).trans ?_
    have hs : 0 ≤ s := (abs_nonneg (a i)).trans (ha i)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg hs _)

end CriticalMixing.IsingUpper
