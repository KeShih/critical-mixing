import CriticalMixing.Core.Interfaces

/-!
# The two signs of the critical coupling
-/

noncomputable section
open scoped Classical

namespace CriticalMixing.IsingUpper

/-- The sign is fixed throughout one application of the entropy argument. -/
class Interaction where
  antiferro : Bool

variable [phase : Interaction]

def signJ : ℝ := if phase.antiferro then -1 else 1

def signedBeta (Δ : ℕ) : ℝ := signJ * betaC Δ

lemma signJ_cases : signJ = 1 ∨ signJ = -1 := by unfold signJ; split <;> simp

@[simp] lemma abs_signJ : |signJ| = 1 := by rcases signJ_cases with h | h <;> simp [h]

@[simp] lemma signJ_sq : signJ ^ 2 = 1 := by rcases signJ_cases with h | h <;> norm_num [h]

@[simp] lemma signJ_mul_self : signJ * signJ = 1 := by rw [← sq, signJ_sq]

lemma abs_signedBeta (Δ : ℕ) : |signedBeta Δ| = |betaC Δ| := by
  rw [signedBeta, abs_mul, abs_signJ, one_mul]

/-- Entropy dissipation for either sign of the critical interaction. -/
def SignedDissipation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
    ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      c * kl ν (gibbs (isingWeight (signedBeta Δ) G)) ^ (3 / 2 : ℝ) / √(n : ℝ) ≤
        diss (isingWeight (signedBeta Δ) G) ν

end CriticalMixing.IsingUpper
