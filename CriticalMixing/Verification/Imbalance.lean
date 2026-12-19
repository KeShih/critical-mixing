import CriticalMixing.Verification.EdgeProducts

/-! A statement in terms of the excess degree above n/2 and numbers of updates. -/
noncomputable section
open scoped Classical
namespace MixingAudit

def imbalance (n Δ : ℕ) : ℝ := max 1 ((2 * (Δ : ℝ) - n) / Real.sqrt n)

def denseTime (n Δ : ℕ) : ℝ :=
  n * Real.sqrt n / imbalance n Δ * Real.log (Real.exp 1 * imbalance n Δ)

def DenseSharp : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    (∀ G : Graph n, G.maxDegree ≤ Δ → Valid (anti n Δ G) ∧
      ∃ k : ℕ, (k : ℝ) ≤ C * denseTime n Δ ∧
        ∀ x, 0 < anti n Δ G x → distance (anti n Δ G) k x ≤ 1/4) ∧
    (∃ G : Graph n, G.maxDegree = Δ ∧
      (∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) ∧
      ∀ k : ℕ, (k : ℝ) < c * denseTime n Δ →
        ∃ x, 0 < anti n Δ G x ∧ 1/4 < distance (anti n Δ G) k x)

end MixingAudit
