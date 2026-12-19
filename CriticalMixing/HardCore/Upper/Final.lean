import CriticalMixing.Core.HardCoreWeak
import CriticalMixing.HardCore.Upper.TheoremB

/-!
# The lane target from Theorem B with vertex-dependent activities
-/

noncomputable section

open scoped Classical

namespace CriticalMixing.HardCoreUpper

theorem hardCoreDissipationWeak_of (h : GeneralDissipation) : HardCoreDissipationWeak := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n Δ hΔ _ G hG ν hν hsupp => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  rw [hardCoreWeight_eq, lambdaC_succ] at *
  have hS : Sys G d (fun _ => lamC d) 1 :=
    ⟨hd, fun v => (G.degree_le_maxDegree v).trans hG, fun _ => lamC_nonneg hd, fun _ => by simp⟩
  have := h (Fin n) G d _ ν hS ⟨hν, hsupp⟩
  simpa [NN, HardCoreUpper.hc] using this

end CriticalMixing.HardCoreUpper
