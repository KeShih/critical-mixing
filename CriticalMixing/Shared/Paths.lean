import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.List

/-!
# Simple paths with prescribed endpoints

The weight of a simple path with `j` edges is `d ^ (-j)`, where the maximum degree is at most `d + 1`.
`PathMoment` and `InducedPathMoment` are Lemma 4.3, eq. (4.8), of the hard-core paper. `PathSquare`
is the second bound in (5.2) of the Ising paper, which follows from `PathMoment`: for a path of length
`j ≥ 1`, the paths of length at least `j` with the same endpoints have total weight at most `C / j`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V]

/-- The simple paths from `x` to `z` with `j` edges, as vertex lists. -/
def simplePaths (G : SimpleGraph V) (x z : V) (j : ℕ) : Finset (List V) :=
  ((univ : Finset {l : List V // l.Nodup}).image Subtype.val).filter fun l =>
    l.IsChain G.Adj ∧ l.head? = some x ∧ l.getLast? = some z ∧ l.length = j + 1

/-- No edge joins two nonconsecutive vertices of the list. -/
def IsInduced (G : SimpleGraph V) (l : List V) : Prop :=
  ∀ (i j : ℕ) (hj : j < l.length) (hij : i + 1 < j), ¬ G.Adj (l[i]'(by omega)) l[j]

/-- The total weight of the simple paths from `x` to `z` with at most `N` edges. -/
def pathWeight (G : SimpleGraph V) (d N : ℕ) (x z : V) : ℝ :=
  ∑ j ∈ range (N + 1), ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j

/-- Lemma 4.3 for all simple paths. Longer paths than `card V` do not exist. -/
def PathMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 2 ≤ d →
    (∀ v, G.degree v ≤ d + 1) → ∀ x z : V,
      ∑ j ∈ range (Fintype.card V), (j : ℝ) * (simplePaths G x z j).card / (d : ℝ) ^ j ≤ C

/-- Lemma 4.3 for induced paths, which saves a factor `d`. -/
def InducedPathMoment : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 2 ≤ d →
    (∀ v, G.degree v ≤ d + 1) → ∀ x z : V,
      ∑ j ∈ range (Fintype.card V),
        (j : ℝ) * ((simplePaths G x z j).filter (IsInduced G)).card / (d : ℝ) ^ j ≤ C / d

/-- The square sum of a row of path weights grows at most logarithmically in the length. -/
def PathSquare : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 2 ≤ d →
    (∀ v, G.degree v ≤ d + 1) → ∀ (N : ℕ) (x : V),
      ∑ z, pathWeight G d N x z ^ 2 ≤ C * (1 + Real.log (N + 1))

end CriticalMixing.Shared
