import CriticalMixing.Core.IsingReduction
import CriticalMixing.Ising.Polynomial
import CriticalMixing.Ising.Upper.Cost.Main
import CriticalMixing.Ising.Upper.Influence.Main
import CriticalMixing.Ising.Upper.Recursion.MeanResponse
import CriticalMixing.Ising.Upper.Reduction
import CriticalMixing.Ising.Upper.Response
import CriticalMixing.Shared.CompareResponse

/-! # Entropy dissipation for either sign of the coupling -/

namespace CriticalMixing

open IsingUpper
open scoped Classical

theorem marginalMeans [Interaction] : MarginalMeans := marginalMeans_of meanResponse Shared.cubicResponse

/-- Entropy dissipation for both signs of the coupling. -/
theorem signedDissipation [Interaction] : SignedDissipation :=
  isingDissipation_of marginalMeans discrepancyCost influenceAfterPinning

theorem isingDissipation : IsingDissipation := by
  simpa only [SignedDissipation, signedBeta, signJ, Bool.false_eq_true, ite_false, one_mul,
    IsingDissipation] using (@signedDissipation ⟨false⟩)

/-- The upper bound allows the degree to be strictly below the cap. -/
theorem antiUpper :
    ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
      tmix (isingPoly (antiC Δ) G) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := @signedDissipation ⟨true⟩
  simp only [SignedDissipation, signedBeta, signJ, ite_true, neg_one_mul] at h
  obtain ⟨c, hc, hd⟩ := h
  refine ⟨8 / c + 1, by positivity, fun n Δ hΔ hn G hG => ?_⟩
  rw [Ising.tmix_anti hΔ]
  exact tmix_of_ising_dissipation (by omega) (isWeight_ising _ G) hc (hd n Δ hΔ hn G hG)

end CriticalMixing
