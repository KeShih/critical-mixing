import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import CriticalMixing.Verification.Connected
import CriticalMixing.Verification.Bipartite
import CriticalMixing.Verification.Inhomogeneous
import CriticalMixing.Ising.Main

/-!
# The three optimal mixing times with common constants

The upper bounds apply below the degree cap. Each lower bound has an
exact-degree witness, connected for positive interaction and two-colourable
for negative interaction and hard-core.
-/

noncomputable section
open scoped Classical ENNReal

namespace CriticalMixing

/-- One pair of absolute constants works for every size, degree and model. -/
def OptimalMixing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    let F := (n : ℝ) ^ (3 / 2 : ℝ)
    let ρ := max 1 (√(n : ℝ) * (1 - (n : ℝ) / (2 * Δ)))
    let A := (n : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log ρ) / ρ
    let H := (n : ℝ) ^ (3 / 2 : ℝ) / √(Δ : ℝ) + n * Real.log n
    (∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
      tmix (isingPoly (ferroC Δ) G) ≤ ENNReal.ofReal (C * F) ∧
      tmix (isingPoly (antiC Δ) G) ≤ ENNReal.ofReal (C * A) ∧
      tmix (hardCoreWeight (lambdaC Δ) G) ≤ ENNReal.ofReal (C * H) ∧
      ∀ ℓ : Fin n → ℝ, (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ lambdaC Δ) →
        tmix (MixingAudit.vectorWeight G ℓ) ≤ ENNReal.ofReal (C * H)) ∧
    (∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ G.Connected ∧
      ENNReal.ofReal (c * F) ≤ tmix (isingPoly (ferroC Δ) G)) ∧
    (∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ G.Colorable 2 ∧
      ENNReal.ofReal (c * A) ≤ tmix (isingPoly (antiC Δ) G)) ∧
    (∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ G.Colorable 2 ∧
      ENNReal.ofReal (c * H) ≤ tmix (hardCoreWeight (lambdaC Δ) G))

namespace Optimal

variable {n : ℕ}

private theorem connected (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (h : ∀ f : Fin n → Bool, (∀ i j, G.Adj i j → f i = f j) → ∀ i j, f i = f j) :
    G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => ?_⟩
  let f := fun w => if G.Reachable u w then true else false
  have hf : ∀ i j, G.Adj i j → f i = f j := by
    intro i j hij
    have e : G.Reachable u i ↔ G.Reachable u j :=
      ⟨fun t => t.trans hij.reachable, fun t => t.trans hij.symm.reachable⟩
    simp only [f, e]
  by_contra hv
  have eq := h f hf u v
  simp [f, hv, SimpleGraph.Reachable.rfl] at eq

private theorem two_colors {G : SimpleGraph (Fin n)}
    (h : ∃ f : Fin n → Bool, ∀ i j, G.Adj i j → f i ≠ f j) : G.Colorable 2 := by
  obtain ⟨f, hf⟩ := h
  let color := fun b : Bool => if b then (1 : Fin 2) else 0
  have inj : Function.Injective color := by
    intro a b
    cases a <;> cases b <;> simp [color]
  exact ⟨SimpleGraph.Coloring.mk (fun i => color (f i)) fun {i j} hij =>
    fun eq => hf i j hij (inj eq)⟩

private theorem lower {w : MixingAudit.State n → ℝ} {R : ℝ}
    (h : ∀ k : ℕ, (k : ℝ) < R →
      ∃ x, 0 < w x ∧ 1/4 < MixingAudit.distance w k x) :
    ENNReal.ofReal R ≤ tmix w := by
  apply le_tmix
  intro k hk
  by_contra! hk'
  obtain ⟨x, hx, hbad⟩ := h k hk'
  rw [MixingAudit.tv_eq] at hbad
  exact (not_lt_of_ge (hk x hx)) hbad

private theorem scale {c C T : ℝ} (h : c ≤ C) (ht : 0 ≤ T) :
    ENNReal.ofReal (c * T) ≤ ENNReal.ofReal (C * T) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h ht)

end Optimal

open MixingAudit Optimal in
/-- Sharp mixing for the two critical edge weights and for the hard-core model. -/
theorem criticalMixing : OptimalMixing := by
  obtain ⟨CF, hF, uF⟩ := isingUpperCap
  obtain ⟨CA, _, uA⟩ := IsingDense.sharp_upper
  obtain ⟨CH, _, uH⟩ := hardCoreUpperCap
  obtain ⟨CV, hV, uV⟩ := vectorUpper
  obtain ⟨cF, hf, lF⟩ := connectedLower
  obtain ⟨cH, hh, lH⟩ := bipartiteLower
  let c := min (min cF (1 / 8192)) cH
  let C := max (max CF CA) (max CH CV)
  have hCF : CF ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCA : CA ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCH : CH ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCV : CV ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hcf : c ≤ cF := (min_le_left _ _).trans (min_le_left _ _)
  have hca : c ≤ 1 / 8192 := (min_le_left _ _).trans (min_le_right _ _)
  have hch : c ≤ cH := min_le_right _ _
  refine ⟨c, C, lt_min (lt_min hf (by norm_num)) hh, hF.trans_le hCF, ?_⟩
  intro n Δ hΔ hn
  have hn0 : 0 < n := by omega
  have f : 0 ≤ isingRate n Δ := by unfold isingRate; positivity
  have a := (IsingDense.rate_pos hn0 Δ).le
  have h : 0 ≤ hardCoreRate n Δ := by
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
    unfold hardCoreRate
    positivity
  refine ⟨fun G hG => ⟨?_, ?_, ?_, fun ℓ hℓ => ?_⟩, ?_, ?_, ?_⟩
  · rw [Ising.tmix_ferro hΔ]
    exact (uF n Δ hΔ hn G hG).trans (scale hCF f)
  · exact (uA n Δ hΔ hn G hG).trans (scale hCA a)
  · exact (uH n Δ hΔ hn G hG).trans (scale hCH h)
  · have hit := (uV n Δ hΔ hn G hG ℓ hℓ).2
    exact ((first_hit (mul_nonneg hV.le h)).mpr hit).trans (scale hCV h)
  · obtain ⟨G, hG, hconn, slow⟩ := lF n Δ hΔ hn
    refine ⟨G, hG, connected hn0 hconn, ?_⟩
    rw [Ising.tmix_ferro hΔ, ← ising_eq hΔ]
    exact (scale hcf f).trans (lower slow)
  · obtain ⟨G, hG, hcol, slow⟩ := antiOptimalLower hΔ hn
    exact ⟨G, hG, two_colors hcol, (scale hca a).trans slow⟩
  · obtain ⟨G, hG, hcol, slow⟩ := lH n Δ hΔ hn
    refine ⟨G, hG, two_colors hcol, ?_⟩
    rw [← hardCore_eq hΔ]
    exact (scale hch h).trans (lower slow)

end CriticalMixing
