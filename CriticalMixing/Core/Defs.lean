import CriticalMixing.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy, variance and the heat-bath updates

Laws on a finite space are real functions. `upd w v ν` is the law obtained from `ν` by one heat-bath
update at `v`, and `siteEnt w ν v = D(ν ‖ ν Q_v)` is the paper's `A_v`: the update keeps the law off
`v` and replaces the conditional law at `v` by that of the Gibbs measure, so this divergence is the
average conditional divergence at `v`.
-/

noncomputable section

namespace CriticalMixing

section Law

variable {Ω : Type*} [Fintype Ω]

/-- A probability distribution on a finite space. -/
structure IsLaw (p : Ω → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x, p x = 1

/-- Relative entropy. It is only meaningful when `p` vanishes wherever `q` does. -/
def kl (p q : Ω → ℝ) : ℝ := ∑ x, p x * Real.log (p x / q x)

/-- The mean of `f` under `p`. -/
def mean (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x

/-- The variance of `f` under `p`. -/
def variance (p f : Ω → ℝ) : ℝ := ∑ x, p x * (f x - mean p f) ^ 2

end Law

section Update

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The law after a heat-bath update at `v`, started from `ν`. -/
def upd (w : (V → Bool) → ℝ) (v : V) (ν : (V → Bool) → ℝ) : (V → Bool) → ℝ := fun τ =>
  (∑ b, ν (Function.update τ v b)) * (w τ / ∑ b, w (Function.update τ v b))

/-- The entropy removed by a heat-bath update at `v`. -/
def siteEnt (w : (V → Bool) → ℝ) (ν : (V → Bool) → ℝ) (v : V) : ℝ := kl ν (upd w v ν)

/-- The total entropy dissipation `A(ν, μ) = ∑ v, A_v`. -/
def diss (w : (V → Bool) → ℝ) (ν : (V → Bool) → ℝ) : ℝ := ∑ v, siteEnt w ν v

/-- The conditional expectation of `f` given all coordinates except `v`. -/
def condExp (w : (V → Bool) → ℝ) (v : V) (f : (V → Bool) → ℝ) : (V → Bool) → ℝ := fun σ =>
  (∑ b, w (Function.update σ v b) * f (Function.update σ v b)) / ∑ b, w (Function.update σ v b)

/-- The Dirichlet form `μ[f (I - P) f] = n⁻¹ ∑ v, μ[Var(f | X_{-v})]`. -/
def dirichlet (w : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ v, ∑ σ, gibbs w σ * (f σ - condExp w v f σ) ^ 2) / Fintype.card V

end Update

end CriticalMixing
