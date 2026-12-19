import CriticalMixing.HardCore.Upper.Candidates.Loss
import CriticalMixing.HardCore.Upper.Candidates.Mean

/-!
# Lemma 8.1

The marginals of the candidates of a regular query, and the loss of derivative mass when one of them is
observed. `WalkContraction` is used only for the monotonicity of `Z_k` in `k`.
-/

noncomputable section

open Finset CriticalMixing.HardCoreUpper.Candidates
open scoped Classical

namespace CriticalMixing.HardCoreUpper

theorem candidateLemma (h1 : TreeComparison) (h2 : WeitzRecursion) (h3 : WalkContraction) :
    CandidateLemma := by
  obtain ⟨C, hC, hT⟩ := treeComparison_iff.1 h1
  obtain ⟨T, hT0, -, hT1⟩ := exists_small 160 (ε := min (1 / 10) (1 / (13824 * C))) (by positivity)
  refine ⟨T, hT0, ?_⟩
  intro V _ _ G d lam ρ₀ F Q t ht htT hS hd hQ hreg z hz
  obtain ⟨h0, hε, hpow⟩ := hT1 t ht htT
  have hδ1 : del t ≤ 1 / 10 := hε.trans (min_le_left _ _)
  have hδ2 : 13824 * C * del t ≤ 1 := by
    have h4 := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have hδ3 : 432 * C * del t ^ 2 ≤ 1 := by
    have h4 : del t ^ 2 ≤ del t := by nlinarith
    have h5 : 432 * C * del t ^ 2 ≤ 432 * C * del t := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 < C * del t := mul_pos hC h0
    linarith
  have hR : Regular G d t lam F Q := ⟨hS.two_le, hS.degree_le, h0, hδ1, hd, hQ, hreg⟩
  have hl' : ∀ v, lam v ≤ lamC d := fun v => by simpa using hS.le v
  exact ⟨mean_le hT hC h2 hR ht hpow hδ3 hS.nonneg hl' ρ₀ hz, fun s fh hh k hk =>
    loss_le hT hC h2 h3 hR ht hpow hδ2 hS.nonneg hl' hz s ρ₀ hh hk⟩

end CriticalMixing.HardCoreUpper
