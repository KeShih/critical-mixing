import CriticalMixing.Verification.Model

noncomputable section
open scoped Classical
namespace MixingAudit

def vectorWeight {n : ℕ} (G : Graph n) (ℓ : Fin n → ℝ) (x : State n) : ℝ :=
  if ∀ u v, x u = true → x v = true → ¬ G.Adj u v then
    ∏ v : Fin n, if x v = true then ℓ v else 1
  else 0

def VectorUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∀ (G : Graph n), G.maxDegree ≤ Δ → ∀ ℓ : Fin n → ℝ,
      (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ ((Δ : ℝ) - 1) ^ (Δ - 1) / ((Δ : ℝ) - 2) ^ Δ) →
      Valid (vectorWeight G ℓ) ∧
      ∃ k : ℕ, (k : ℝ) ≤ C * hardCoreRate n Δ ∧
        ∀ x, 0 < vectorWeight G ℓ x → distance (vectorWeight G ℓ) k x ≤ 1/4

def BipartiteLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∃ G : Graph n, G.maxDegree = Δ ∧
      (∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) ∧
      ∀ k : ℕ, (k : ℝ) < c * hardCoreRate n Δ →
        ∃ x, 0 < hardCore n Δ G x ∧ 1/4 < distance (hardCore n Δ G) k x

/-- Connectivity means that every two-colouring that is constant across
every edge is globally constant. Here n is always at least four. -/
def ConnectedLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∃ G : Graph n, G.maxDegree = Δ ∧
      (∀ col : Fin n → Bool, (∀ u v, G.Adj u v → col u = col v) → ∀ u v, col u = col v) ∧
      ∀ k : ℕ, (k : ℝ) < c * isingRate n Δ →
        ∃ x, 0 < ising n Δ G x ∧ 1/4 < distance (ising n Δ G) k x

end MixingAudit
