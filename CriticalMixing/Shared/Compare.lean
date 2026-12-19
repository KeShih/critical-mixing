import CriticalMixing.Core.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two comparisons between marginal and global entropy

Both statements are from the joint draft `combined/comparison.tex` and serve both models.
Coordinates are occupation indicators in `{0, 1}`; an Ising spin is `2 X - 1`, so influence row sums
are the same and fields differ by a factor `2`.

* `FieldComparison` is Lemma "Restricted field comparison". It bounds the marginal divergences on a set
  `I` with the exact constant `R`, given row sums at most `R` along one explicit segment of fields.
* `CubicResponse` is Lemma "Cubic response". It turns a modulus of continuity `b ^ (1/3)` for the means
  into bounds for the weighted squares of the mean differences.
-/

noncomputable section

open Finset

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The occupation indicator of `i`. -/
def occ (σ : V → Bool) (i : V) : ℝ := if σ i then 1 else 0

/-- The probability that `i` is occupied. -/
def marg (π : (V → Bool) → ℝ) (i : V) : ℝ := mean π fun σ => occ σ i

/-- The covariance of the occupation indicators of `i` and `j`. -/
def covar (π : (V → Bool) → ℝ) (i j : V) : ℝ :=
  mean π (fun σ => occ σ i * occ σ j) - marg π i * marg π j

/-- The law proportional to `exp (∑ i, h i * X i)` times `π`. -/
def tilt (π : (V → Bool) → ℝ) (h : V → ℝ) : (V → Bool) → ℝ :=
  gibbs fun σ => π σ * Real.exp (∑ i, h i * occ σ i)

/-- The divergence between Bernoulli laws of means `q` and `p`. -/
def bernKL (q p : ℝ) : ℝ := q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- The field at parameter `u` on the segment of one-site likelihood ratios. -/
def ratioField (I : Finset V) (R : ℝ) (p q : V → ℝ) (u : ℝ) (i : V) : ℝ :=
  if i ∈ I then
    Real.log ((1 - u + u * (q i / p i)) / (1 - u + u * ((1 - q i) / (1 - p i)))) / R else 0

/-- Restricted field comparison: `s ∑_{i ∈ I} D(ξ_i ‖ π_i) ≤ R D(ξ ‖ π)`. -/
def FieldComparison : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (π ξ : (V → Bool) → ℝ), IsLaw π → IsLaw ξ →
    (∀ σ, π σ = 0 → ξ σ = 0) → ∀ (I : Finset V) (R s : ℝ), 0 < R → 0 < s → s ≤ 1 →
      (∀ i ∈ I, 0 < marg π i ∧ marg π i < 1) →
      (∀ u, 0 ≤ u → u < s → ∀ i ∈ I,
        ∑ j ∈ I, |covar (tilt π (ratioField I R (marg π) (marg ξ) u)) i j| ≤
          R * covar (tilt π (ratioField I R (marg π) (marg ξ) u)) i i) →
      s * ∑ i ∈ I, bernKL (marg ξ i) (marg π i) ≤ R * kl ξ π

/-- Cubic response: mean squares of relative changes, in total and above a threshold `ε`. -/
def CubicResponse : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (π ξ : (V → Bool) → ℝ), IsLaw π → IsLaw ξ →
    (∀ σ, π σ = 0 → ξ σ = 0) → ∀ (I : Finset V) (w : V → ℝ) (K : ℝ), 0 < K →
      (∀ i ∈ I, 0 < w i) →
      (∀ i ∈ I, |marg ξ i - marg π i| ≤ 3 * K / 4 * w i) →
      (∀ (h : V → ℝ) (b : ℝ), 0 ≤ b → b ≤ 1 → (∀ i, |h i| ≤ b) → (∀ i, i ∉ I → h i = 0) →
        ∀ i ∈ I, |marg (tilt π h) i - marg π i| ≤ K * w i * b ^ (1 / 3 : ℝ)) →
      (∑ i ∈ I, (marg ξ i - marg π i) ^ 2 / w i ≤
        2 * √(3 * (3 * K / 4) ^ 3 * (∑ i ∈ I, w i) * kl ξ π)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∑ i ∈ I with ε * w i < |marg ξ i - marg π i|, (marg ξ i - marg π i) ^ 2 / w i ≤
          16 * (3 * K / 4) ^ 3 * kl ξ π / ε ^ 2

end CriticalMixing.Shared
