import CriticalMixing.Entropy.Combine
import CriticalMixing.Entropy.HardLinear
import CriticalMixing.HardCore.Upper.Main

/-! # Entropy dissipation at all divergences and all site activities up to criticality -/

noncomputable section
open scoped Classical
namespace CriticalMixing.HardCoreUpper

def StrongHardCoreEntropy (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d ℓ 1 → SubLaw (hcW G ℓ) ν →
      let H := kl ν (hc G ℓ)
      c * H * min 1 √((1 + H) / NN V d) ≤ diss (hcW G ℓ) ν

theorem hardCoreEntropy : ∃ c : ℝ, 0 < c ∧ StrongHardCoreEntropy c := by
  have hm := linearMarginals (largeMarginals marginalBounds) influenceBound_unconditional marginalBounds
  have hl := linearDissipation_of entropyCurve (linearDecay hm entropyCurve posteriorBridge)
    entropyEstimates.2.1 entropyEstimates.2.2
  obtain ⟨a, ha, h⟩ := hl
  obtain ⟨b, hb, k⟩ := generalDissipation
  refine ⟨min a b / 2, by positivity, ?_⟩
  intro V _ _ G d ℓ ν hS hν
  have hH := Shared.kl_nonneg_of_ac hν.toIsLaw (hc_isLaw G hS.nonneg) (hν.ac hS.nonneg)
  have hN : 0 < NN V d := lt_of_lt_of_le zero_lt_one (NN_ge_one V d)
  refine combine_dissipation ha hb hH hN ?_ (k V G d ℓ ν hS hν)
  have h₁ := h V G d ℓ ν hS hν
  simpa only [← mul_div_assoc, mul_one] using h₁

theorem StrongHardCoreEntropy.mono {a b : ℝ} (h : StrongHardCoreEntropy a) (hab : b ≤ a) :
    StrongHardCoreEntropy b := by
  intro V _ _ G d ℓ ν hS hν
  have hH := Shared.kl_nonneg_of_ac hν.toIsLaw (hc_isLaw G hS.nonneg) (hν.ac hS.nonneg)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hH)
    (le_min zero_le_one (Real.sqrt_nonneg _))).trans (h V G d ℓ ν hS hν)

end CriticalMixing.HardCoreUpper

namespace CriticalMixing
open HardCoreUpper

/-- Specialization to the constant critical activity. -/
theorem hardCoreDissipation : HardCoreDissipation := by
  obtain ⟨c, hc, h⟩ := hardCoreEntropy
  refine ⟨c, hc, fun n Δ hΔ _ G hG ν hν hsupp => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  rw [hardCoreWeight_eq, lambdaC_succ] at *
  have hS : Sys G d (fun _ => lamC d) 1 :=
    ⟨hd, fun v => (G.degree_le_maxDegree v).trans hG, fun _ => lamC_nonneg hd, fun _ => by simp⟩
  simpa [NN, HardCoreUpper.hc] using h (Fin n) G d _ ν hS ⟨hν, hsupp⟩

end CriticalMixing
