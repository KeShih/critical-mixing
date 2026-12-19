import CriticalMixing.Verification.EdgeProducts
import CriticalMixing.Verification.Variants

/-!
# Entropy dissipation in terms of conditional probabilities

The right hand side sums the conditional divergences over the sites. Each
configuration with zero input mass contributes zero.
-/

noncomputable section
open scoped Classical
namespace MixingAudit
variable {n : ℕ}

/-- Conditional probability of the actual bit given all other bits. -/
def conditionalBit (w : State n → ℝ) (i : Fin n) (x : State n) : ℝ :=
  w x / (w (Function.update x i true) + w (Function.update x i false))

def EntropyBound (c N : ℝ) (w : State n → ℝ) : Prop :=
  ∀ ν : State n → ℝ, (∀ x, 0 ≤ ν x) → (∑ x, ν x) = 1 →
    (∀ x, w x = 0 → ν x = 0) →
    let H := ∑ x, ν x * Real.log (ν x / stationary w x)
    c * H * min 1 (Real.sqrt ((1 + H) / N)) ≤
      ∑ i : Fin n, ∑ x, ν x * Real.log (conditionalBit ν i x / conditionalBit w i x)

/-- The same positive absolute constant works for both Ising signs and
every vector of hard-core activities in the critical box. -/
def CommonEntropy : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∀ G : Graph n, G.maxDegree ≤ Δ →
      EntropyBound c n (ferro n Δ G) ∧ EntropyBound c n (anti n Δ G) ∧
      ∀ ℓ : Fin n → ℝ,
        (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ ((Δ : ℝ) - 1) ^ (Δ - 1) / ((Δ : ℝ) - 2) ^ Δ) →
        EntropyBound c (1 + n / ((Δ : ℝ) - 1)) (vectorWeight G ℓ)

end MixingAudit
