import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
A direct statement in numbers of updates. This module depends only on Mathlib.
It uses no extended real, no mixing-time infimum and no worst-case supremum.
-/

noncomputable section
open scoped Classical
namespace MixingAudit

abbrev State (n : ℕ) := Fin n → Bool
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Model := (n Δ : ℕ) → Graph n → State n → ℝ

def ising : Model := fun _ Δ G x =>
  Real.exp (Real.artanh (1 / ((Δ : ℝ) - 1)) *
    ∑ e ∈ G.edgeFinset, if x e.out.1 = x e.out.2 then (1 : ℝ) else -1)

def hardCore : Model := fun n Δ G x =>
  let d := Δ - 1
  let activity := (d : ℝ) ^ d / ((d : ℝ) - 1) ^ (d + 1)
  if ∀ u v, x u = true → x v = true → ¬ G.Adj u v then
    ∏ v : Fin n, if x v = true then activity else 1
  else 0

variable {n : ℕ}

def stationary (w : State n → ℝ) (y : State n) : ℝ :=
  w y / (∑ z, w z)

/-- Pick a vertex with probability 1/n. Choose one of its two replacements
with probability proportional to its weight, adding every route to y. -/
def step (w : State n → ℝ) (x y : State n) : ℝ :=
  (1 / (n : ℝ)) * ∑ v : Fin n, ∑ b : Bool,
    if Function.update x v b = y then
      w (Function.update x v b) /
        (w (Function.update x v true) + w (Function.update x v false))
    else 0

/-- Forward law from the point mass at x, advanced one site per step. -/
def law (w : State n → ℝ) (x : State n) : ℕ → State n → ℝ
  | 0, y => if x = y then 1 else 0
  | k+1, y => ∑ z, law w x k z * step w z y

def distance (w : State n → ℝ) (k : ℕ) (x : State n) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, |law w x k y - stationary w y|

/-- A valid stationary distribution, positive denominators from feasible starts,
and a probability law supported on feasible configurations at every time. -/
def Valid (w : State n → ℝ) : Prop :=
  (0 < ∑ z, w z) ∧ (∀ x, 0 ≤ w x) ∧ (∑ x, stationary w x) = 1 ∧
  (∀ y, (∑ x, stationary w x * step w x y) = stationary w y) ∧
  ∀ x, 0 < w x →
    (∀ v, 0 < w (Function.update x v true) + w (Function.update x v false)) ∧
    ∀ k : ℕ, (∑ y, law w x k y) = 1 ∧
      (∀ y, 0 ≤ law w x k y) ∧ (∀ y, w y = 0 → law w x k y = 0)

/-- A common time for all feasible starts on each graph of degree at most Δ.
For each n,Δ one graph of degree exactly Δ witnesses failure at every earlier time
below the lower bound. The two constants precede both size parameters. -/
def Sharp (model : Model) (rate : ℕ → ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
      (∀ G : Graph n, G.maxDegree ≤ Δ →
        Valid (model n Δ G) ∧
        ∃ k : ℕ, (k : ℝ) ≤ C * rate n Δ ∧
          ∀ x, 0 < model n Δ G x → distance (model n Δ G) k x ≤ 1/4) ∧
      (∃ G : Graph n, G.maxDegree = Δ ∧
        ∀ k : ℕ, (k : ℝ) < c * rate n Δ →
          ∃ x, 0 < model n Δ G x ∧ 1/4 < distance (model n Δ G) k x)

def isingRate (n _ : ℕ) := (n : ℝ) ^ (3 / 2 : ℝ)
def hardCoreRate (n Δ : ℕ) :=
  (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt Δ + n * Real.log n

end MixingAudit
