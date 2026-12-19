import CriticalMixing.Core.Interfaces
import CriticalMixing.Shared.Compare
import CriticalMixing.Shared.Paths
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm

/-!
# Upper bound for the critical hard-core model: shared definitions

Everything is a finite sum of real functions on `V → Bool`. There are no subtypes: **deleting a vertex
means setting its activity to zero**. A hard-core law on the induced subgraph `G[U]` is the law
`hc G ℓ` whose activity vector `ℓ` vanishes off `U`, and the free set is `{v | ℓ v ≠ 0}`.

| Paper | Lean |
|---|---|
| `λ_c(Δ)`, `d = Δ - 1` | `lamC d` |
| hard-core law, activities `ℓ` | `hc G ℓ` (weight `hcW G ℓ`) |
| degree at most `d + 1`, `0 ≤ ℓ ≤ b λ_c` | `Sys G d ℓ b` |
| `p_i`, `Cov`, `v_i`, `D_Ber` | `occ p i`, `cov p i j`, `var1 p i`, `berKL q p` |
| tilt by a field `h`, by a function `g` | `hc G (fld ℓ h)` (equal to `Shared.tilt`), `tilt p g` |
| query `Q`: deleted set and label | `Q : St V = Finset V × V` |
| marginal of a query, `K_i`, `Z_j`, `Φ` | `pr`, `Kc`, `Z`, `Phi` (with fuel) |
| order law (fixed or uniform orders) | `Ω : V → Ord V → ℝ`, `detOrd ρ₀`, `unifOrd` |
| uniform walk, killed at dead queries | `uw G d Ω ℓ`, static walk `sw G d Ω` |
| record `Y = (S, X_S, R₊)` | `Rec V`, `obs X S E` |
| `ξ = ν(· ∣ Y)`, `π = μ(· ∣ Y)` | `post ν r Y`, `post μ r Y` |
| activities of `π` on the free set | `act G lam r Y` |
| `𝔼_Y`, `F(t)` | `recE ν t r`, `FF G lam ν t` |

A query is determined, as far as its marginal and its subtree are concerned, by the set `Q.1` of
deleted vertices and the label `Q.2`, so prefixes and their orders are never stored. The weights
`w_{iQ}` of Proposition 6.1 appear only through the linear functional `prefSum`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

/-! ## Scalars -/

/-- The critical activity in terms of `d = Δ - 1`. -/
def lamC (d : ℕ) : ℝ := (d : ℝ) ^ d / ((d : ℝ) - 1) ^ (d + 1)

/-- Bernoulli relative entropy. -/
abbrev berKL (q p : ℝ) : ℝ := Shared.bernKL q p

/-- The parent probability in (4.1): local activity `l`, child probabilities `q i` for `i ∈ s`. -/
def par {ι : Type} (l : ℝ) (s : Finset ι) (q : ι → ℝ) : ℝ :=
  (l * ∏ i ∈ s, (1 - q i)) / (1 + l * ∏ i ∈ s, (1 - q i))

theorem par_empty {ι : Type} (l : ℝ) (q : ι → ℝ) : par l ∅ q = l / (1 + l) := by simp [par]

theorem par_singleton {ι : Type} (l : ℝ) (i : ι) (q : ι → ℝ) :
    par l {i} q = (l * (1 - q i)) / (1 + l * (1 - q i)) := by simp [par]

/-- The scaled message `u = √d artanh √p` in (4.2). -/
def msg (d : ℕ) (p : ℝ) : ℝ := √(d : ℝ) * Real.artanh √p

/-- The largest input probability allowed in Lemma 4.1. -/
def qMax (d : ℕ) : ℝ := Real.exp 1 * lamC d / (1 + Real.exp 1 * lamC d)

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Hard-core laws with vertex-dependent activities -/

/-- No two occupied vertices are adjacent. -/
def Indep (G : SimpleGraph V) (σ : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → ¬(σ u = true ∧ σ v = true)

/-- The hard-core weight with activities `ℓ`. A site of zero activity is vacant. -/
def hcW (G : SimpleGraph V) (ℓ : V → ℝ) (σ : V → Bool) : ℝ :=
  if Indep G σ then ∏ v, (if σ v = true then ℓ v else 1) else 0

/-- The hard-core law with activities `ℓ`. -/
def hc (G : SimpleGraph V) (ℓ : V → ℝ) : (V → Bool) → ℝ := gibbs (hcW G ℓ)

/-- Standing assumptions: `2 ≤ d`, maximum degree at most `d + 1`, activities in `[0, b λ_c]`. -/
structure Sys (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (b : ℝ) : Prop where
  two_le : 2 ≤ d
  degree_le : ∀ v, G.degree v ≤ d + 1
  nonneg : ∀ v, 0 ≤ ℓ v
  le : ∀ v, ℓ v ≤ b * lamC d

/-- `ν` is a probability distribution that vanishes wherever `w` does, so `ν ≪ gibbs w`. -/
structure SubLaw {Ω : Type} [Fintype Ω] (w ν : Ω → ℝ) : Prop extends IsLaw ν where
  supp : ∀ σ, w σ = 0 → ν σ = 0

/-- The probability that `v` is occupied. -/
abbrev occ (p : (V → Bool) → ℝ) (v : V) : ℝ := Shared.marg p v

/-- The covariance of the occupations of `u` and `v`. -/
abbrev cov (p : (V → Bool) → ℝ) (u v : V) : ℝ := Shared.covar p u v

/-- The variance `p_v (1 - p_v)` of the occupation of `v`. -/
def var1 (p : (V → Bool) → ℝ) (v : V) : ℝ := occ p v * (1 - occ p v)

theorem occ_eq_sum (p : (V → Bool) → ℝ) (v : V) :
    occ p v = ∑ σ, if σ v = true then p σ else 0 := by
  simp only [occ, Shared.marg, mean, Shared.occ, mul_ite, mul_one, mul_zero]

theorem cov_eq_sum (p : (V → Bool) → ℝ) (u v : V) :
    cov p u v = (∑ σ, if σ u = true ∧ σ v = true then p σ else 0) - occ p u * occ p v := by
  simp only [cov, occ, Shared.covar, mean, Shared.occ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : σ u = true <;> by_cases h2 : σ v = true <;> simp [h1, h2]

theorem cov_self (p : (V → Bool) → ℝ) (v : V) : cov p v v = var1 p v := by
  rw [cov_eq_sum, var1, occ_eq_sum]
  simp only [and_self]
  ring

/-- Activities tilted by the field `h`; `hc G (fld ℓ h)` is the law `π^h`. -/
def fld (ℓ h : V → ℝ) : V → ℝ := fun v => ℓ v * Real.exp (h v)

/-- The law proportional to `e^g p`. -/
def tilt (p g : (V → Bool) → ℝ) : (V → Bool) → ℝ := gibbs fun σ => p σ * Real.exp (g σ)

/-- The parameter `N = 1 + n / d`. -/
def NN (V : Type) [Fintype V] (d : ℕ) : ℝ := 1 + (Fintype.card V : ℝ) / d

/-! ## Queries with ordered deletions -/

/-- A query: the set of vertices deleted so far, and the current label. -/
abbrev St (V : Type) := Finset V × V

/-- A linear order of the vertices, restricted to neighbourhoods when it is used. -/
abbrev Ord (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- Activities after deleting the set `A`. -/
def cut (ℓ : V → ℝ) (A : Finset V) : V → ℝ := fun v => if v ∈ A then 0 else ℓ v

/-- The label is present and free. -/
def Live (ℓ : V → ℝ) (Q : St V) : Prop := Q.2 ∉ Q.1 ∧ ℓ Q.2 ≠ 0

/-- Some neighbour of the label is deleted, so at most `d` slots remain. Every query below the top has
this property, since its parent is deleted. -/
def Nontop (G : SimpleGraph V) (Q : St V) : Prop := ∃ u ∈ Q.1, G.Adj Q.2 u

/-- The exact marginal of a query. It is zero at a dead query. -/
def pr (G : SimpleGraph V) (ℓ : V → ℝ) (Q : St V) : ℝ := occ (hc G (cut ℓ Q.1)) Q.2

/-- The query for the neighbour `u`: delete the current label and the neighbours preceding `u`. -/
def child (G : SimpleGraph V) (ρ : Ord V) (Q : St V) (u : V) : St V :=
  (Q.1 ∪ insert Q.2 ((G.neighborFinset Q.2).filter fun w => ρ w < ρ u), u)

/-- The coefficient `K = √(p p_i)` in (4.2). -/
def Kc (G : SimpleGraph V) (ℓ : V → ℝ) (Q Q' : St V) : ℝ := √(pr G ℓ Q * pr G ℓ Q')

/-- An order law assigns to each label a probability distribution on orders. Orders are drawn
independently at each query. -/
def IsOrd (Ω : V → Ord V → ℝ) : Prop := ∀ v, IsLaw (Ω v)

/-- Fixed orders. -/
def detOrd (ρ₀ : V → Ord V) : V → Ord V → ℝ := fun v ρ => if ρ = ρ₀ v then 1 else 0

/-- Independent uniform orders. -/
def unifOrd : V → Ord V → ℝ := fun _ _ => 1 / (Fintype.card (Ord V) : ℝ)

/-- The order average of the sum over paths of length `j` of the products of the `K`, with the
terminal weight `g` at a live query. -/
def Zg (G : SimpleGraph V) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) (g : St V → ℝ) : ℕ → St V → ℝ
  | 0, Q => if Live ℓ Q then g Q else 0
  | j + 1, Q => ∑ ρ, Ω Q.2 ρ * ∑ u ∈ G.neighborFinset Q.2,
      Kc G ℓ Q (child G ρ Q u) * Zg G Ω ℓ g j (child G ρ Q u)

/-- The derivative mass `Z_j`. -/
def Z (G : SimpleGraph V) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) : ℕ → St V → ℝ := Zg G Ω ℓ fun _ => 1

/-- The sum `Φ` of absolute log-odds derivatives in (4.10), expanded to `k` levels. It increases
with `k` and is constant from `k = card V` on. -/
def Phi (G : SimpleGraph V) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) : ℕ → St V → ℝ
  | 0, _ => 0
  | k + 1, Q => if Live ℓ Q then 1 + ∑ ρ, Ω Q.2 ρ * ∑ u ∈ G.neighborFinset Q.2,
      pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u) else 0

/-- One step of the uniform walk: each slot has probability `1 / d`, and the walk is killed at dead
queries. -/
def uw (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) (g : St V → ℝ) : St V → ℝ :=
  fun Q => ∑ ρ, Ω Q.2 ρ * ((∑ u ∈ G.neighborFinset Q.2,
    if Live ℓ (child G ρ Q u) then g (child G ρ Q u) else 0) / d)

/-- The static walk, on the original graph with every vertex present. -/
def sw (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) : (St V → ℝ) → St V → ℝ :=
  uw G d Ω fun _ => 1

/-! ## Records -/

/-- A record `Y = (S, X_S, R₊)`: the revealed set, its occupied part, and the reported set. -/
@[ext] structure Rec (V : Type) where
  S : Finset V
  O : Finset V
  R : Finset V

/-- The record of the configuration `X` when `S` is revealed and the report coins are `E`. -/
def obs (X : V → Bool) (S E : Finset V) : Rec V :=
  ⟨S, S.filter fun v => X v = true, E.filter fun v => X v = true⟩

/-- Adding the full observations of `X` on `B`. -/
def Rec.add (Y : Rec V) (X : V → Bool) (B : Finset V) : Rec V :=
  ⟨Y.S ∪ B, Y.O ∪ B.filter fun v => X v = true, Y.R⟩

/-- The configuration agrees with the record. -/
def Compat (Y : Rec V) (X : V → Bool) : Prop :=
  (Y.S.filter fun v => X v = true) = Y.O ∧ ∀ v ∈ Y.R, X v = true

/-- The likelihood of `X` given the record, up to a factor that does not depend on `X`: an unreported
occupied site costs `e^{-r}`. -/
def lik (r : ℝ) (Y : Rec V) (X : V → Bool) : ℝ :=
  if Compat Y X then Real.exp (-r * (univ.filter fun v => X v = true).card) else 0

/-- The conditional law given the record, on all of `V → Bool`. -/
def post (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) : (V → Bool) → ℝ :=
  gibbs fun X => p X * lik r Y X

/-- The activities of the conditional hard-core law on the free set, zero at fixed sites. -/
def act (G : SimpleGraph V) (lam : V → ℝ) (r : ℝ) (Y : Rec V) : V → ℝ := fun v =>
  if v ∈ Y.S ∨ v ∈ Y.R ∨ ∃ u ∈ Y.O ∪ Y.R, G.Adj u v then 0 else lam v * Real.exp (-r)

/-- The image of a law under switching off the known occupied sites. -/
def freeLaw (Y : Rec V) (p : (V → Bool) → ℝ) : (V → Bool) → ℝ := fun τ =>
  ∑ X, if (fun v => X v && decide (v ∉ Y.O ∪ Y.R)) = τ then p X else 0

/-- The probability that a random subset of `A` with density `p` equals `B`. -/
def bern (p : ℝ) (A B : Finset V) : ℝ := ∏ v ∈ A, if v ∈ B then p else 1 - p

/-- The expectation over the record: `X ~ ν`, revealed set of density `t`, report coins of density
`1 - e^{-r}`. -/
def recE (ν : (V → Bool) → ℝ) (t r : ℝ) (f : Rec V → ℝ) : ℝ :=
  ∑ X, ν X * ∑ S : Finset V, bern t univ S * ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E *
    f (obs X S E)

/-- The expected remaining relative entropy. -/
def Frem (ν μ : (V → Bool) → ℝ) (t r : ℝ) : ℝ :=
  recE ν t r fun Y => kl (post ν r Y) (post μ r Y)

/-- The mean discrepancy `z_i = q_i - p_i`. It vanishes at fixed sites. -/
def disc (ν μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) : ℝ :=
  occ (post ν r Y) i - occ (post μ r Y) i

/-- The conditional expectation over a second round of reveals of density `θ`, given the record. -/
def fresh (ν : (V → Bool) → ℝ) (r θ : ℝ) (Y : Rec V) (f : (V → Bool) → Finset V → ℝ) : ℝ :=
  ∑ X, post ν r Y X * ∑ B ∈ (Y.S)ᶜ.powerset, bern θ (Y.S)ᶜ B * f X B

/-! ## Parameters as functions of the time `t` -/

/-- `δ = log(e/t)^{-2}`. -/
def del (t : ℝ) : ℝ := ((1 - Real.log t) ^ 2)⁻¹

/-- `r = t δ`. -/
def rt (t : ℝ) : ℝ := t * del t

/-- `a = Δ / d`. -/
def aa (d : ℕ) : ℝ := ((d : ℝ) + 1) / d

/-- The block length `m`. -/
def mB (t : ℝ) : ℕ := ⌊del t ^ 1000 / t⌋₊

/-- `α = t m`. -/
def al (t : ℝ) : ℝ := t * mB t

/-- The comparison depth `K`. -/
def KB (t : ℝ) : ℕ := ⌈(del t)⁻¹ ^ 100⌉₊

/-- `h₀ = m + K + 3`. -/
def hB (t : ℝ) : ℕ := mB t + KB t + 3

/-- The first tested position `j₀`. -/
def jB (t : ℝ) : ℕ := ⌈del t * mB t⌉₊

/-- The number of blocks `J₀`. -/
def JB (t : ℝ) : ℕ := ⌈1 / (del t * al t)⌉₊

/-- The number of initial levels `l₀`. -/
def lB (t : ℝ) : ℕ := 2 * ⌈(del t)⁻¹ ^ 3⌉₊ + 1

/-- The expected remaining entropy at time `t`. -/
def FF (G : SimpleGraph V) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (t : ℝ) : ℝ :=
  Frem ν (hc G lam) t (rt t)

/-- The orders used in Sections 6-9: fixed for `d ≤ δ^{-2}`, uniform for `d > δ^{-2}`. -/
def OrdOK (d : ℕ) (t : ℝ) (Ω : V → Ord V → ℝ) : Prop :=
  ((d : ℝ) ≤ (del t)⁻¹ ^ 2 ∧ ∃ ρ₀, Ω = detOrd ρ₀) ∨ ((del t)⁻¹ ^ 2 < (d : ℝ) ∧ Ω = unifOrd)

/-! ## Blocks, bad rows and tests -/

/-- The event `E_Q` in (6.2), for the activities `ℓ` of the conditional law. -/
def EQ (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (Q : St V) : Prop :=
  Live ℓ Q ∧ ∃ h : V → ℝ, (∀ v, |h v| ≤ rt t / 2) ∧
    1 - (aa d - 1000 * del t) * al t < Z G Ω (fld ℓ h) (hB t) Q

/-- `∑_Q w_{iQ} g(Q)` for the weights of Proposition 6.1: the static walk from `i` read at the
prefix lengths `l + j h₀` for `1 ≤ l ≤ l₀` and `0 ≤ j < J₀`. -/
def prefSum (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (g : St V → ℝ) (i : V) : ℝ :=
  ∑ l ∈ Icc 1 (lB t), ∑ j ∈ range (JB t), (sw G d Ω)^[l + j * hB t] g (∅, i)

/-- The set `B(Y)` of exceptional rows in (6.3). -/
def BadRow (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (i : V) : Prop :=
  del t ^ 24 < prefSum G d Ω t (fun Q => if EQ G d Ω t ℓ Q then 1 else 0) i

/-- The value `U_Q(X)` in (7.2) of a test with weights `ρ`, coefficients `c` and means `p`. -/
def UQ {M : ℕ} (t : ℝ) (p : V → ℝ) (ρ : Fin M → ℝ) (c : Fin M → V → ℝ) (X : V → Bool) : ℝ :=
  ∑ k, ρ k * max (∑ z, c k z * (p z - if X z = true then 1 else 0) - del t) 0

/-- Proposition 7.1(iii) for one record, with activities `ℓ` of the conditional law. -/
structure TestFamily (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (C : ℝ)
    (A : ℕ) {M : ℕ} (ρ : St V → Fin M → ℝ) (c : St V → Fin M → V → ℝ) : Prop where
  rho_nonneg : ∀ Q k, 0 ≤ ρ Q k
  rho_sum : ∀ Q, ∑ k, ρ Q k ≤ 1
  c_nonneg : ∀ Q k z, 0 ≤ c Q k z
  c_free : ∀ Q k z, ℓ z = 0 → c Q k z = 0
  c_le : ∀ Q k z, c Q k z ≤ √t
  c_sum : ∀ Q k, ∑ z, c Q k z ≤ C * d
  column : ∀ z, ∑ i, prefSum G d Ω t (fun Q => ∑ k, ρ Q k * c Q k z) i ≤ C * d * (del t)⁻¹ ^ A

/-! ## The local test of Section 8 -/

/-- The depth `R` in (8.2). -/
def RB (d : ℕ) (t : ℝ) : ℕ := 1 + ⌈Real.logb d ((del t)⁻¹ ^ 8)⌉₊

/-- The lower scores `w_s^*` in (8.2), for a vacant (`false`) and an occupied (`true`) site. -/
def wS (d : ℕ) (t : ℝ) (s : Bool) : ℝ :=
  (1 - del t) * aa d ^ 2 * (d : ℝ) ^ (if s then 1 else 0) / (d : ℝ) ^ RB d t

/-- The activities `λ_v e^{-r}` on the set `F`, zero elsewhere. -/
def freeAct (lam : V → ℝ) (r : ℝ) (F : Finset V) : V → ℝ := fun v =>
  if v ∈ F then lam v * Real.exp (-r) else 0

/-- The probability that the local walk of `K` steps from `Q` succeeds: it stays in `F` off the
deleted set, is an induced path, and meets only activities at least `(1 - δ^160) λ_c`. -/
def regMass (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V) : ℝ :=
  ∑ z, (((Shared.simplePaths G Q.2 z (KB t)).filter fun l => Shared.IsInduced G l ∧
    ∀ w ∈ l, w ∉ Q.1 ∧ w ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam w).card : ℝ) / (d : ℝ) ^ KB t

/-- The candidates of a query: the endpoints of the paths with `R` edges in its current graph. -/
def cand (G : SimpleGraph V) (d : ℕ) (t : ℝ) (F : Finset V) (Q : St V) : Finset V :=
  univ.filter fun z => ∃ l ∈ Shared.simplePaths G Q.2 z (RB d t), ∀ w ∈ l, w ∉ Q.1 ∧ w ∈ F

/-- The free set after pinning `z` to `s`. -/
def pinFree (G : SimpleGraph V) (F : Finset V) (z : V) (s : Bool) : Finset V :=
  if s then F \ insert z (G.neighborFinset z) else F.erase z

end CriticalMixing.HardCoreUpper
