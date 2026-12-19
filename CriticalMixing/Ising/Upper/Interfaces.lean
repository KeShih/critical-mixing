import CriticalMixing.Ising.Upper.Setup

/-!
# Interfaces for the Ising upper bound

`Reduction.lean` proves `IsingDissipation` from `MarginalMeans` (Lemma 2.1), `DiscrepancyCost`
(Lemma 2.2) and `InfluenceAfterPinning` (Lemma 2.3). These are propositions to be proved, not axioms.
`MarginalRecursion` (3.1) and `CovariancePaths` (3.4) are the two facts from Section 3.1 that the
proofs of these lemmas share. The path bounds (5.1) and (5.2) are replaced by `Shared.PathSquare`.

Differences from the paper:
* Lemma 2.1 is stated with a tail bound for `ζ_i` in place of the fourth moment. `Response.lean` derives
  it from `MeanResponse` and `Shared.CubicResponse`, so only the second bound of (2.6) has to be proved.
* Lemma 2.2 is stated for the mean discrepancies `ζ_i`, which is where Section 4 ends. The passage to
  `D_i` by (2.4) and the integration of (2.3) belong to the reduction.
* Only (2.10) is stated from Lemma 2.3. Estimate (2.9), hence Section 5.2, is not needed: `θ` is an
  absolute constant and (2.7) holds at `r = θ`, so (2.9) only improves the final constant.
* The exponents `12`, `24` and `1 / 14` are replaced by quantified ones.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

/-- **The mean response**, the second bound of Lemma 2.1: fields of size at most `s` move every mean by
at most `C s ^ (1/3)`. With `Shared.CubicResponse` it gives `MarginalMeans`, see `Response.lean`. -/
def MeanResponse [Interaction] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
    3 ≤ Δ → G.maxDegree ≤ Δ → ∀ (S : Finset V) (τ : V → Bool) (a : V → ℝ) (s : ℝ),
      (∀ i, |a i| ≤ s) → ∀ i,
        |smean (critLaw Δ G S τ a) i - smean (critLaw Δ G S τ 0) i| ≤ C * s ^ (1 / 3 : ℝ)

/-- **Lemma 2.1, marginal means.** The first bound is stated for every law `ξ` on the configurations
that agree with the pins. The paper bounds `∑ ζ_i ^ 4` by `C D(ξ ‖ π)`, which implies this tail bound.
At pinned sites both differences vanish. -/
def MarginalMeans [Interaction] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
    3 ≤ Δ → G.maxDegree ≤ Δ → ∀ (S : Finset V) (τ : V → Bool),
      (∀ ξ : (V → Bool) → ℝ, IsLaw ξ → (∀ σ, ¬ Agree S σ τ → ξ σ = 0) → ∀ ε : ℝ, 0 < ε →
        ∑ i with ε < |smean ξ i - smean (critLaw Δ G S τ 0) i|,
          (smean ξ i - smean (critLaw Δ G S τ 0) i) ^ 2 ≤
            C * kl ξ (critLaw Δ G S τ 0) / ε ^ 2) ∧
      ∀ (a : V → ℝ) (s : ℝ), (∀ i, |a i| ≤ s) → ∀ i,
        |smean (critLaw Δ G S τ a) i - smean (critLaw Δ G S τ 0) i| ≤ C * s ^ (1 / 3 : ℝ)

/-- **Lemma 2.2, endpoint and exceptional sites**, for the mean discrepancies. The paper has `M = 12`
in the first bound and `M = 24` in the second one. -/
def DiscrepancyCost [Interaction] : Prop :=
  ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
    3 ≤ Δ → G.maxDegree ≤ Δ → ∀ ν : (V → Bool) → ℝ, IsLaw ν → ∀ ρ : ℝ, 0 < ρ →
      (ρ ≤ 1 → ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ Sᶜ, disc Δ G ν S τ i ^ 2 ≤
        C * (1 - ρ) / ρ ^ M * diss (isingWeight (signedBeta Δ) G) ν) ∧
      (ρ ≤ 1 / 2 → ∀ B : Finset V → Finset V, (∀ S, B S ⊆ Sᶜ) →
        (∀ i, ∑ S with i ∈ B S, bern ρ S ≤ ρ ^ M) →
        ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ B S, disc Δ G ν S τ i ^ 2 ≤
          C * diss (isingWeight (signedBeta Δ) G) ν)

/-- **Lemma 2.3, influence after pinning**, at low densities (2.10). The leading constant is one, and
the row sum includes the diagonal. The exceptional set depends only on the pinned set. -/
def InfluenceAfterPinning [Interaction] : Prop :=
  ∀ M : ℕ, ∃ θ α C : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < α ∧ α ≤ 1 / 3 ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
      3 ≤ Δ → G.maxDegree ≤ Δ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ θ →
        ∃ B : Finset V → Finset V, (∀ S, B S ⊆ Sᶜ) ∧
          (∀ i, ∑ S with i ∈ B S, bern ρ S ≤ ρ ^ M) ∧
          ∀ S, ∀ i ∈ Sᶜ, i ∉ B S → ∀ (τ : V → Bool) (a : V → ℝ), (∀ j, |a j| ≤ 16 * ρ) →
            ρ * ∑ j, |scov (critLaw Δ G S τ a) i j| ≤
              (1 + C * ρ ^ α) * svar (critLaw Δ G S τ a) i

/-- **The marginal recursion (3.1)**, in terms of means: `U_i = atanh(μ X_i)` and
`f(U_j) = atanh(t · μ X_j)`. A pinned neighbour has mean `±1` and sends the message `±J`. -/
def MarginalRecursion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V)
    (τ : V → Bool) (g : V → ℝ) (i : V), i ∉ S → ∀ l : List V, l.Nodup → (∀ v, v ∈ l ↔ G.Adj i v) →
      Real.artanh (smean (pinLaw J G S τ g) i) =
        g i + ∑ k : Fin l.length, Real.artanh (Real.tanh (J s(i, l[k])) *
          smean (pinLaw J (G.deleteIncidenceSet i) S τ (switchField J i l k g)) l[k])

/-- **The covariance bound (3.4).** Couplings lie in `[-q, q]` and may depend on the edge; the fields
and the pins are arbitrary. -/
def CovariancePaths : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Sym2 V → ℝ) (G : SimpleGraph V) (q : ℝ),
    (∀ e, |J e| ≤ q) → ∀ (S : Finset V) (τ : V → Bool) (g : V → ℝ) (i j : V),
      |scov (pinLaw J G S τ g) i j| ≤ pathKernel G (Real.tanh q) Sᶜ (Fintype.card V) i j

end CriticalMixing.IsingUpper
