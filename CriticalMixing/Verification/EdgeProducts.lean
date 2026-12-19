import CriticalMixing.Verification.Model

/-! Independent edge products. The negative interaction favours disagreement. -/
noncomputable section
open scoped Classical
namespace MixingAudit

def ferro : Model := fun _ Δ G x =>
  ∏ e ∈ G.edgeFinset, if x e.out.1 = x e.out.2 then (Δ : ℝ) / (Δ - 2) else 1

def anti : Model := fun _ Δ G x =>
  ∏ e ∈ G.edgeFinset, if x e.out.1 = x e.out.2 then ((Δ : ℝ) - 2) / Δ else 1

/-- An upper bound on all graphs under the degree cap, with no restriction on odd cycles.
The lower witness is a graph of degree exactly Δ with a proper two-colouring. -/
def AntiSharp : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    (∀ G : Graph n, G.maxDegree ≤ Δ → Valid (anti n Δ G) ∧
      ∃ k : ℕ, (k : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) ∧
        ∀ x, 0 < anti n Δ G x → distance (anti n Δ G) k x ≤ 1/4) ∧
    (2 * Δ ≤ n → ∃ G : Graph n, G.maxDegree = Δ ∧
      (∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) ∧
      ∀ k : ℕ, (k : ℝ) < c * (n : ℝ) ^ (3 / 2 : ℝ) →
        ∃ x, 0 < anti n Δ G x ∧ 1/4 < distance (anti n Δ G) k x)

end MixingAudit
