import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Matrix.Mul

/-!
# Optimal mixing at the tree uniqueness threshold: definitions and statements

Configurations are maps `V → Bool`. A model is a nonnegative weight on configurations.

* `gibbs w` is the normalized weight, and `glauber w` is the single-site heat-bath chain: choose a
  uniformly random vertex and resample its value conditionally on all the others.
* `tmix w` is the least number of steps after which the total variation distance to `gibbs w` is at
  most `1/4` from every starting configuration of positive weight. It takes values in `ℝ≥0∞`, and
  equals `∞` for a chain that never gets that close, so no upper bound can hold for a junk reason.
* `worstMix n Δ w` is the supremum of `tmix` over graphs on `n` vertices of maximum degree `Δ`.

`IsingMixing` and `HardCoreMixing` are the two target statements. Both constants are absolute: they
are chosen before `n` and `Δ`. The condition `Δ < n` holds for every graph of maximum degree `Δ`.
-/

open scoped ENNReal

noncomputable section

namespace CriticalMixing

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The probability distribution proportional to the weight `w`. -/
def gibbs (w : (V → Bool) → ℝ) (σ : V → Bool) : ℝ := w σ / ∑ τ, w τ

/-- Single-site Glauber dynamics: the probability of moving from `σ` to `τ` in one step. -/
def glauber (w : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℝ := fun σ τ =>
  (∑ v, if ∀ u, u ≠ v → τ u = σ u then w τ / ∑ b, w (Function.update σ v b) else 0) /
    Fintype.card V

/-- Total variation distance. -/
def tv {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- The mixing time to total variation distance `1/4` from the worst feasible start. -/
def tmix (w : (V → Bool) → ℝ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : ∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4), (k : ℝ≥0∞)

end Chain

open scoped Classical in
/-- The worst mixing time of the model `w` over `n`-vertex graphs of maximum degree `Δ`. -/
def worstMix (n Δ : ℕ) (w : SimpleGraph (Fin n) → (Fin n → Bool) → ℝ) : ℝ≥0∞ :=
  ⨆ (G : SimpleGraph (Fin n)) (_ : G.maxDegree = Δ), tmix (w G)

section Models

variable {V : Type*} [Fintype V]

/-- The spin `±1` encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

open scoped Classical in
/-- The zero-field Ising weight `exp (β ∑_{uv ∈ E} x_u x_v)`. -/
def isingWeight (β : ℝ) (G : SimpleGraph V) (σ : V → Bool) : ℝ :=
  Real.exp (β * ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ e)

open scoped Classical in
/-- The hard-core weight: `lam ^ |I|` on independent sets `I`, and zero otherwise. -/
def hardCoreWeight (lam : ℝ) (G : SimpleGraph V) (σ : V → Bool) : ℝ :=
  if ∀ u v, G.Adj u v → ¬(σ u = true ∧ σ v = true) then
    lam ^ (Finset.univ.filter fun v => σ v = true).card else 0

end Models

/-- The critical inverse temperature `½ log (Δ / (Δ - 2))` of the ferromagnetic Ising model. -/
def betaC (Δ : ℕ) : ℝ := Real.log ((Δ : ℝ) / (Δ - 2)) / 2

/-- The critical hard-core activity `(Δ - 1)^(Δ - 1) / (Δ - 2)^Δ`. -/
def lambdaC (Δ : ℕ) : ℝ := ((Δ : ℝ) - 1) ^ (Δ - 1) / ((Δ : ℝ) - 2) ^ Δ

/-- **Optimal mixing of the critical Ising model.** The worst-case mixing time is `Θ(n^{3/2})`. -/
def IsingMixing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ENNReal.ofReal (c * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ worstMix n Δ (isingWeight (betaC Δ)) ∧
    worstMix n Δ (isingWeight (betaC Δ)) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (3 / 2 : ℝ))

/-- **Optimal mixing of the critical hard-core model.** The worst-case mixing time is
`Θ(n log n + n √(n/Δ))`. -/
def HardCoreMixing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ENNReal.ofReal (c * (n * Real.log n + n * √((n : ℝ) / Δ))) ≤
      worstMix n Δ (hardCoreWeight (lambdaC Δ)) ∧
    worstMix n Δ (hardCoreWeight (lambdaC Δ)) ≤
      ENNReal.ofReal (C * (n * Real.log n + n * √((n : ℝ) / Δ)))

end CriticalMixing
