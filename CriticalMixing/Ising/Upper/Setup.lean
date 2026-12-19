import CriticalMixing.Ising.Sign
import CriticalMixing.Shared.Paths
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Ising laws with pins and fields: shared definitions

A law is a real function on `V → Bool`, also after pinning: the pinned law lives on all of `V → Bool`
and vanishes off the configurations that agree with the pin values. Thus no subtype of free sites is
needed, sums over the free set `F = V \ S` are sums over `Sᶜ`, and only the restriction of the pin
configuration `τ : V → Bool` to the pinned set `S` matters.

| Paper | Lean |
|---|---|
| `t = 1 / (Δ - 1)`, `b = ±β_c(Δ)` | `1 / ((Δ : ℝ) - 1)`, `signedBeta Δ` |
| `π_a`, pins `(S, τ)`, field `a` | `critLaw Δ G S τ a` |
| `μ_{J,g}`, edge couplings `J`, pins | `pinLaw J G S τ g` |
| `ξ = ν(· | X_S = τ)` | `pinned S ν τ` |
| `π X_i`, `Cov_π(X_i, X_j)`, `Var_π X_i` | `smean π i`, `scov π i j`, `svar π i` |
| `ζ_i = ξ X_i - π X_i` | `disc Δ G ν S τ i` |
| `ℙ(S)` for density `ρ` | `bern ρ S` |
| `H(ρ) = 𝔼 D(ξ ‖ π)` | `pinEnt ν μ ρ` |
| `K_{q,F}(i, j)`, paths of length at most `N` | `pathKernel G (tanh q) F N i j` |
-/

noncomputable section

open Finset

namespace CriticalMixing.IsingUpper

section Energy

variable {V : Type} [Fintype V]

/-- The product of the two spins at the ends of an edge. -/
def bond (σ : V → Bool) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩ e

open scoped Classical in
/-- The interaction `∑_{uv ∈ E} J_{uv} x_u x_v`. -/
def energy (J : Sym2 V → ℝ) (G : SimpleGraph V) (σ : V → Bool) : ℝ :=
  ∑ e ∈ G.edgeFinset, J e * bond σ e

end Energy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two configurations agree on the set `S`. -/
def Agree (S : Finset V) (σ τ : V → Bool) : Prop := ∀ v ∈ S, σ v = τ v

instance (S : Finset V) (σ τ : V → Bool) : Decidable (Agree S σ τ) :=
  inferInstanceAs (Decidable (∀ v ∈ S, σ v = τ v))

/-- The Ising weight with edge couplings `J`, pins `τ` on `S` and fields `a`. -/
def pinWeight (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (a : V → ℝ)
    (σ : V → Bool) : ℝ :=
  if Agree S σ τ then Real.exp (energy J G σ + ∑ v, a v * spin (σ v)) else 0

/-- The Ising law with edge couplings `J`, pins `τ` on `S` and fields `a`. The fields on `S` do not
matter. -/
def pinLaw (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (a : V → ℝ) :
    (V → Bool) → ℝ := gibbs (pinWeight J G S τ a)

/-- The critical Ising law with pins `τ` on `S` and fields `a`, which is `π_a` in the paper. -/
def critLaw [Interaction] (Δ : ℕ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (a : V → ℝ) :
    (V → Bool) → ℝ := pinLaw (fun _ => signedBeta Δ) G S τ a

/-- The mean of the spin at `i`. -/
def smean (p : (V → Bool) → ℝ) (i : V) : ℝ := ∑ σ, p σ * spin (σ i)

/-- The covariance of the spins at `i` and `j`. -/
def scov (p : (V → Bool) → ℝ) (i j : V) : ℝ :=
  ∑ σ, p σ * (spin (σ i) * spin (σ j)) - smean p i * smean p j

/-- The variance of the spin at `i`. For a law it equals `1 - (smean p i) ^ 2`. -/
def svar (p : (V → Bool) → ℝ) (i : V) : ℝ := scov p i i

/-- The probability `p(X_S = τ_S)`. -/
def margin (S : Finset V) (p : (V → Bool) → ℝ) (τ : V → Bool) : ℝ :=
  ∑ σ, if Agree S σ τ then p σ else 0

/-- The conditional law `p(· | X_S = τ_S)`, as a function on all configurations. It is zero when the
condition has probability zero. -/
def pinned (S : Finset V) (p : (V → Bool) → ℝ) (τ σ : V → Bool) : ℝ :=
  if Agree S σ τ then p σ / margin S p τ else 0

/-- The mean discrepancy `ζ_i = ξ X_i - π X_i` for the pins `τ` on `S`. It vanishes for `i ∈ S`
whenever `ν(X_S = τ_S) > 0`. -/
def disc [Interaction] (Δ : ℕ) (G : SimpleGraph V) (ν : (V → Bool) → ℝ) (S : Finset V) (τ : V → Bool) (i : V) :
    ℝ := smean (pinned S ν τ) i - smean (critLaw Δ G S τ 0) i

/-- The probability of the pinned set `S` when each site is pinned independently with
probability `ρ`. -/
def bern (ρ : ℝ) (S : Finset V) : ℝ := ρ ^ S.card * (1 - ρ) ^ Sᶜ.card

/-- The pinned entropy `H(ρ) = 𝔼_{S, τ} D(ν(· | τ_S) ‖ μ(· | τ_S))`, where `S` has density `ρ` and
`τ` has law `ν`. -/
def pinEnt (ν μ : (V → Bool) → ℝ) (ρ : ℝ) : ℝ :=
  ∑ S, bern ρ S * ∑ τ, ν τ * kl (pinned S ν τ) (pinned S μ τ)

/-- The kernel `∑_P s ^ |P|` over the simple paths from `x` to `z` of length at most `N` with all
vertices in `F`. It vanishes unless `x ∈ F` and `z ∈ F`, and its diagonal is one on `F`. -/
def pathKernel (G : SimpleGraph V) (s : ℝ) (F : Finset V) (N : ℕ) (x z : V) : ℝ :=
  ∑ j ∈ range (N + 1), ((Shared.simplePaths G x z j).filter fun l => ∀ v ∈ l, v ∈ F).card * s ^ j

/-- The fields after deleting `i` in the marginal recursion (3.1): when the neighbours of `i` are
listed as `l`, the `k`-th comparison shifts the earlier neighbours by `+J` and the later ones
by `-J`. -/
def switchField (J : Sym2 V → ℝ) (i : V) (l : List V) (k : ℕ) (g : V → ℝ) : V → ℝ := fun v =>
  g v + (if v ∈ l.take k then J s(i, v) else 0) - (if v ∈ l.drop (k + 1) then J s(i, v) else 0)

end CriticalMixing.IsingUpper
