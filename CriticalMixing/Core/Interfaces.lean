import CriticalMixing.Core.Defs

/-!
# The five intermediate statements

`IsingMixing` follows from `IsingDissipation` (Lemma 1.2 of the Ising paper) and `IsingSlow`
(Lemma 1.3). `HardCoreMixing` follows from `HardCoreDissipation` (Theorem B of the hard-core paper),
`HardCoreSlow` (Section 2, for every degree) and `HardCoreCoupon` (the star in Section 2.3).
These are propositions to be proved, not assumptions: no axiom is introduced for them.
-/

noncomputable section

open scoped ENNReal Classical

namespace CriticalMixing

/-- Entropy dissipation for the critical Ising model. -/
def IsingDissipation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
    ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      c * kl ν (gibbs (isingWeight (betaC Δ) G)) ^ (3 / 2 : ℝ) / √(n : ℝ) ≤
        diss (isingWeight (betaC Δ) G) ν

/-- A slow observable for the critical Ising model. -/
def IsingSlow : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
    ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (isingWeight (betaC Δ) G) f ∧
      c * (n : ℝ) ^ (3 / 2 : ℝ) * dirichlet (isingWeight (betaC Δ) G) f ≤
        variance (gibbs (isingWeight (betaC Δ) G)) f

/-- Entropy dissipation for the critical hard-core model, with `N = 1 + n / (Δ - 1)`. -/
def HardCoreDissipation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
    ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      (∀ σ, hardCoreWeight (lambdaC Δ) G σ = 0 → ν σ = 0) →
      c * kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) *
          min 1 √((1 + kl ν (gibbs (hardCoreWeight (lambdaC Δ) G))) / (1 + n / ((Δ : ℝ) - 1))) ≤
        diss (hardCoreWeight (lambdaC Δ) G) ν

/-- A slow observable for the critical hard-core model, at every degree. -/
def HardCoreSlow : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
    ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (hardCoreWeight (lambdaC Δ) G) f ∧
      c * (n * √((n : ℝ) / Δ)) * dirichlet (hardCoreWeight (lambdaC Δ) G) f ≤
        variance (gibbs (hardCoreWeight (lambdaC Δ) G)) f

/-- The coupon-collector lower bound when the degree is nearly linear in `n`. -/
def HardCoreCoupon : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → (n : ℝ) ≤ Δ * Real.log n ^ 2 →
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
      ENNReal.ofReal (c * (n * Real.log n)) ≤ tmix (hardCoreWeight (lambdaC Δ) G)

end CriticalMixing
