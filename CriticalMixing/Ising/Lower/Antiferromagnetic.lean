import CriticalMixing.Core.IsingReduction
import CriticalMixing.Ising.Lower.Main
import CriticalMixing.Ising.Polynomial

/-!
# A slow bipartite graph for the antiferromagnetic Ising model
-/

noncomputable section
open scoped Classical

namespace CriticalMixing

/-- At the antiferromagnetic tree threshold the lower bound already holds
on bipartite graphs, with an absolute constant for all `2 * Δ ≤ n`. -/
theorem antiLower {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : 2 * Δ ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
      (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      ENNReal.ofReal (1 / 4608 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ tmix (isingPoly (antiC Δ) G) := by
  let base : IsingLower.LiftBase := ⟨true⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨G, hG, hb, f, hf, hslow⟩ := IsingLower.slow_lift hΔ (n := n)
    (by change 2 * Δ ≤ n; exact hn)
  obtain ⟨c, hc⟩ := hb rfl
  refine ⟨G, hG, ⟨c, hc⟩, ?_⟩
  rw [Ising.tmix_anti hΔ, Ising.tmix_bipartite (betaC Δ) hc,
    show 1 / 4608 * (n : ℝ) ^ (3 / 2 : ℝ) = 1 / 2304 * (n : ℝ) ^ (3 / 2 : ℝ) / 2 by ring]
  exact le_tmix_of_slow (isWeight_ising _ G) hf hslow

end CriticalMixing
