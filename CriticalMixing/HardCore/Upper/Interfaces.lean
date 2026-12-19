import CriticalMixing.HardCore.Upper.Setup
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Upper bound for the critical hard-core model: the statements between the sections

Every item is a proposition to be proved, not an assumption. Constants are absolute: they are chosen
before the graph, the degree, the activities, the input law and the time. The paper's `P_δ` is
written `C * (del t)⁻¹ ^ A` with `C` and `A` chosen first, and "for sufficiently small `T`" is an
existential `T` in front of `0 < t ≤ T`. Such statements compose by taking the least `T`.

Lemma 4.3 is `Shared.PathMoment` and `Shared.InducedPathMoment`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

/-! ## Section 4: the marginal recursion -/

/-- The vacancy recursion (4.1), in any order. Deleted neighbours contribute the factor one. -/
def WeitzRecursion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : V → ℝ), (∀ v, 0 ≤ ℓ v) →
    ∀ (ρ : Ord V) (Q : St V),
      pr G ℓ Q = par (cut ℓ Q.1 Q.2) (G.neighborFinset Q.2) fun u => pr G ℓ (child G ρ Q u)

/-- The comparisons (4.3) of a marginal with its activity. -/
def MarginalBounds : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ), Sys G d ℓ (Real.exp 1) → ∀ v,
      c * ℓ v ≤ occ (hc G ℓ) v ∧ occ (hc G ℓ) v ≤ ℓ v ∧ occ (hc G ℓ) v ≤ qMax d ∧
        occ (hc G ℓ) v ≤ C / d ∧ c ≤ 1 - occ (hc G ℓ) v

/-- Lemma 4.1. The `d - #s` missing slots are dummies: each has input zero, and so distance at least
one from `u_* = msg d (1 / d)`. -/
def SquaredContraction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) (s : Finset ι), s.card ≤ d →
    ∀ (l : ℝ) (q : ι → ℝ), 0 ≤ l → l ≤ lamC d → (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) →
      c * ((d * par l s q - 1) ^ 2 + (1 - l / lamC d)) ≤ 1 - d * par l s q * ∑ i ∈ s, q i ∧
      1 - d * par l s q * ∑ i ∈ s, q i ≤ 2 * (1 - ∑ i ∈ s, √(par l s q * q i)) ∧
      c / d * (∑ i ∈ s, (msg d (q i) - msg d (1 / d)) ^ 2 + (d - s.card)) ≤
        1 - ∑ i ∈ s, √(par l s q * q i)

/-- The mean square contraction obtained by integrating (4.5), and the sup-norm contraction (4.6)
in the form `M' ≤ M / √(1 + c M²)`, which makes sense for every `M`. -/
def MessageContraction : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) (s : Finset ι), s.card ≤ d →
    ∀ (l : ℝ) (q q' : ι → ℝ), 0 ≤ l → l ≤ lamC d → (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) →
      (∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) →
      (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤
        (∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2) / d ∧
      ∀ M : ℝ, (∀ i ∈ s, |msg d (q i) - msg d (q' i)| ≤ M) → 0 ≤ M →
        (msg d (par l s q) - msg d (par l s q')) ^ 2 * (1 + c * M ^ 2) ≤ M ^ 2

/-- The probability that the uniform walk on words, with slots `D w` at the word `w`, meets a bad word
within `k` steps. -/
def stopM {ι : Type} (d : ℕ) (D : List ι → Finset ι) (Bad : List ι → Prop) : ℕ → List ι → ℝ
  | 0, w => if Bad w then 1 else 0
  | k + 1, w => if Bad w then 1 else (∑ i ∈ D w, stopM d D Bad k (w ++ [i])) / d

/-- Lemma 4.2(i) and (4.7): two recursions on the same slots. Nodes are words, `D w` contains every
slot that is present in one of the two systems, and an absent node has activity zero. The top may have
`d + 1` slots. No condition is imposed beyond the first bad word. Without bad words and with `γ = 0`
this is Lemma 4.2(i). -/
def TreeComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) (D : List ι → Finset ι),
    (D []).card ≤ d + 1 → (∀ w, w ≠ [] → (D w).card ≤ d) →
    ∀ (l l' p p' : List ι → ℝ) (Bad : List ι → Prop) (k : ℕ) (γ : ℝ), 1 ≤ k → 0 ≤ γ →
      (∀ w, 0 ≤ l w ∧ l w ≤ lamC d ∧ 0 ≤ l' w ∧ l' w ≤ lamC d) →
      (∀ w, 0 ≤ p w ∧ p w ≤ qMax d ∧ 0 ≤ p' w ∧ p' w ≤ qMax d) →
      (∀ w : List ι, w.length < k → (∀ w', w' <+: w → ¬Bad w') →
        p w = par (l w) (D w) (fun i => p (w ++ [i])) ∧
        p' w = par (l' w) (D w) (fun i => p' (w ++ [i])) ∧
        ((l w = 0 ∧ l' w = 0) ∨
          (0 < l w ∧ 0 < l' w ∧ |Real.log (l w) - Real.log (l' w)| ≤ γ))) →
      |msg d (p []) - msg d (p' [])| ≤ C * (1 / √(k : ℝ) + k * γ + √(stopM d D Bad k []))

/-- Lemma 4.2(ii): a nonlinear tilt whose value changes by at most `b` on each removal of an occupied
vertex. Pinnings are included, since they only change `ℓ` and `g`. -/
def NonlinearTilt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ), Sys G d ℓ 1 → ∀ (g : (V → Bool) → ℝ) (b : ℝ), 0 ≤ b → b ≤ 1 →
      (∀ σ v, hcW G ℓ σ ≠ 0 → |g σ - g (Function.update σ v false)| ≤ b) → ∀ v,
        |occ (tilt (hc G ℓ) g) v - occ (hc G ℓ) v| ≤ C * b ^ (1 / 3 : ℝ) * occ (hc G ℓ) v ∧
        |var1 (tilt (hc G ℓ) g) v - var1 (hc G ℓ) v| ≤ C * b ^ (1 / 3 : ℝ) * var1 (hc G ℓ) v

/-- The first bound in (4.9) with a general terminal weight. With `g = Z_k` it gives the bound for
`Z_{j+k}`, with an indicator the bound for a set of terminal queries, and with `j = 1` the
supermartingale property. The second part is the monotonicity of `Z_j`. -/
def WalkContraction : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ)
    (Ω : V → Ord V → ℝ), Sys G d ℓ 1 → IsOrd Ω → ∀ Q : St V, Nontop G Q →
      (∀ (g : St V → ℝ) (j : ℕ), Zg G Ω ℓ g j Q ^ 2 ≤ (uw G d Ω ℓ)^[j] (fun Q' => g Q' ^ 2) Q) ∧
      ∀ j, 0 ≤ Z G Ω ℓ (j + 1) Q ∧ Z G Ω ℓ (j + 1) Q ≤ Z G Ω ℓ j Q ∧ Z G Ω ℓ j Q ≤ 1

/-- The influence bound (4.11), for any order law. -/
def InfluenceBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ℓ : V → ℝ) (Ω : V → Ord V → ℝ),
    (∀ v, 0 ≤ ℓ v) → IsOrd Ω → ∀ v, ℓ v ≠ 0 →
      ∑ w, |cov (hc G ℓ) v w| ≤ var1 (hc G ℓ) v * Phi G Ω ℓ (Fintype.card V) (∅, v)

/-- Lemma 4.4(i). -/
def SubcriticalInfluence : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (Ω : V → Ord V → ℝ) (r : ℝ), 0 < r → r ≤ 1 → Sys G d ℓ (Real.exp (-r / 2)) →
      IsOrd Ω →
      (∀ Q : St V, Nontop G Q → ∀ j : ℕ, Z G Ω ℓ j Q ≤ Real.exp (-c * r * j)) ∧
      ∀ (Q : St V) (k : ℕ), Phi G Ω ℓ k Q ≤ C / r

/-- The rows and columns of the static walk (end of Section 6). -/
def StaticWalkSums : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ),
    2 ≤ d → (∀ v, G.degree v ≤ d + 1) → IsOrd Ω → ∀ (l : ℕ) (z : V),
      (sw G d Ω)^[l] (fun _ => 1) (∅, z) ≤ aa d ∧
      ∑ i, (sw G d Ω)^[l] (fun Q => if Q.2 = z then 1 else 0) (∅, i) ≤ aa d

/-! ## Section 5: marginals and relative entropy -/

/-- The bound (5.2) for the sites whose probability grows by a large factor. -/
def LargeMarginals : Prop :=
  ∃ B C : ℝ, 2 < B ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ), Sys G d ℓ 1 → SubLaw (hcW G ℓ) ξ →
      ∑ i with B * occ (hc G ℓ) i < occ ξ i,
        (berKL (occ ξ i) (occ (hc G ℓ) i) + |occ ξ i - occ (hc G ℓ) i|) ≤ C * kl ξ (hc G ℓ)

/-- Lemma 5.1, with one constant `B` for (5.2) and (5.3). It follows from `LargeMarginals`,
`Shared.CubicResponse` with weights `p_i` and `NonlinearTilt`. Lemma 5.2 of the paper is not used:
`Shared.FieldComparison` replaces it, with the exact constant. -/
def MarginalEntropy : Prop :=
  ∃ B C : ℝ, 2 < B ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ), Sys G d ℓ 1 → SubLaw (hcW G ℓ) ξ →
      let q := occ ξ; let p := occ (hc G ℓ); let D := kl ξ (hc G ℓ)
      (∑ i with B * p i < q i, (berKL (q i) (p i) + |q i - p i|) ≤ C * D) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∑ i with q i ≤ B * p i ∧ ε * p i < |q i - p i|, (q i - p i) ^ 2 / p i ≤ C / ε ^ 2 * D) ∧
      ∑ i, berKL (q i) (p i) ≤ C * (D + √(NN V d * D))

/-- The consequence (5.6), with the activities as weights. It follows from `Shared.FieldComparison` with
`s = 1/2` on the sites with `q_i ≤ B p_i`, and from (5.2). -/
def WeightedSplit : Prop :=
  ∃ B C : ℝ, 2 < B ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ) (r : ℝ), 0 < r → r ≤ 1 → Sys G d ℓ (Real.exp (-r)) →
      SubLaw (hcW G ℓ) ξ →
      let q := occ ξ; let p := occ (hc G ℓ); let D := kl ξ (hc G ℓ)
      (∑ i with ℓ i ≠ 0 ∧ q i ≤ B * p i, (q i - p i) ^ 2 / ℓ i ≤ C / r * D) ∧
      (∑ i with B * p i < q i, |q i - p i| ≤ C * D) ∧
      ∑ i, berKL (q i) (p i) ≤ C / r * D

/-- Lemma 5.3. -/
def SubcriticalDissipation : Prop :=
  ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ), Sys G d ℓ (Real.exp (-r₀)) →
      SubLaw (hcW G ℓ) ξ → kl ξ (hc G ℓ) ≤ C * diss (hcW G ℓ) ξ

/-! ## Section 3: records and the entropy curve -/

/-- The partial derivative of the remaining entropy in the reveal probability. -/
def RevealDerivative : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ν μ : (V → Bool) → ℝ), IsLaw μ → SubLaw μ ν →
    ∀ t r : ℝ, 0 ≤ t → t < 1 → 0 ≤ r →
      HasDerivAt (fun s => Frem ν μ s r)
        (-(recE ν t r fun Y => ∑ i, berKL (occ (post ν r Y) i) (occ (post μ r Y) i)) / (1 - t)) t

/-- The partial derivative of the remaining entropy in the report parameter. -/
def ReportDerivative : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ν μ : (V → Bool) → ℝ), IsLaw μ → SubLaw μ ν →
    ∀ t r : ℝ, 0 ≤ t → t ≤ 1 → 0 < r →
      HasDerivAt (fun s => Frem ν μ t s)
        (-recE ν t r fun Y => ∑ i, (occ (post ν r Y) i *
          Real.log (occ (post ν r Y) i / occ (post μ r Y) i) -
            occ (post ν r Y) i + occ (post μ r Y) i)) r

/-- The bound (3.3) for this channel. -/
def DataProcessing : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ν μ : (V → Bool) → ℝ), IsLaw μ → SubLaw μ ν →
    ∀ t r : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ r → ∀ i,
      recE ν t r (fun Y => siteEnt (post μ r Y) (post ν r Y) i) ≤ siteEnt μ ν i

/-- Lemma 3.1 for the curve `F`, with its value and continuity at zero and its signs. -/
def EntropyCurve : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ T < 1 / 4 ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 →
      SubLaw (hcW G lam) ν →
      FF G lam ν 0 = kl ν (hc G lam) ∧ ContinuousOn (FF G lam ν) (Set.Icc 0 T) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ T → 0 ≤ FF G lam ν t) ∧
      ∀ t : ℝ, 0 < t → t ≤ T → ∃ D : ℝ, HasDerivAt (FF G lam ν) D t ∧ D ≤ 0 ∧
        -D ≤ (1 + C * del t) * recE ν t (rt t) fun Y =>
          ∑ i, berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i)

/-- The conditional law of the free part given a record of positive probability is a hard-core law on
the free set, and all quantities used later can be read on either side. -/
def PosteriorBridge : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ)
    (ν : (V → Bool) → ℝ) (r : ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν → 0 ≤ r →
    ∀ (X : V → Bool) (S E : Finset V), ν X ≠ 0 →
      let Y := obs X S E; let ℓ := act G lam r Y
      let π := post (hc G lam) r Y; let ξ := post ν r Y
      freeLaw Y π = hc G ℓ ∧ SubLaw (hcW G ℓ) (freeLaw Y ξ) ∧
      kl (freeLaw Y ξ) (hc G ℓ) = kl ξ π ∧
      (∀ i, ℓ i ≠ 0 → occ π i = occ (hc G ℓ) i ∧ occ ξ i = occ (freeLaw Y ξ) i) ∧
      (∀ i, ℓ i = 0 → occ ξ i = occ π i) ∧
      (∀ i j, cov π i j = cov (hc G ℓ) i j) ∧
      diss (hcW G ℓ) (freeLaw Y ξ) ≤ ∑ i, siteEnt π ξ i

/-- The second bound in (3.4). It follows from the last part of `MarginalEntropy` by averaging. The first
bound in (3.4), and with it Lemma 4.4(ii), is not needed for the rate `min 1 √(H / N)`. -/
def RoughDecay : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
    ∀ t D : ℝ, 0 < t → t ≤ T → HasDerivAt (FF G lam ν) D t →
      -D ≤ C * (FF G lam ν t + √(NN V d * FF G lam ν t))

/-- The sharp bound (3.5). -/
def SharpDecay : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
    ∀ t D : ℝ, 0 < t → t ≤ T → HasDerivAt (FF G lam ν) D t →
      -D ≤ (1 + C * del t) / t * FF G lam ν t

/-- The bound (3.6), at every fixed time. -/
def FixedTimeEntropy : Prop :=
  ∀ T : ℝ, 0 < T → T < 1 / 4 → ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 →
      SubLaw (hcW G lam) ν → FF G lam ν T ≤ C * diss (hcW G lam) ν

/-- Theorem B with vertex-dependent activities and the rate `min 1 √(H / N)`, which is enough for the
mixing time (`CriticalMixing.HardCoreDissipationWeak`). -/
def GeneralDissipation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
      c * kl ν (hc G lam) * min 1 √(kl ν (hc G lam) / NN V d) ≤ diss (hcW G lam) ν

/-! ## Section 6: the leading constant -/

/-- Proposition 6.1(ii). It holds for every order law. The weights of part (i) are built into
`prefSum`, whose row and column sums are controlled by `StaticWalkSums`. -/
def LeadingConstant : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ), 0 < t → t ≤ T → Sys G d ℓ (Real.exp (-rt t)) →
      IsOrd Ω → ∀ i, ℓ i ≠ 0 → ¬BadRow G d Ω t ℓ i → ∀ h : V → ℝ, (∀ v, |h v| ≤ rt t / 2) →
        ∀ k, Phi G Ω (fld ℓ h) k (∅, i) ≤ (1 + C * del t) / t

/-! ## Section 7: two rounds of observations -/

/-- The conditional density `β` of the blue colour in (7.1). -/
def betaB (t : ℝ) : ℝ :=
  (1 - t) * t ^ (3 / 2 : ℝ) / (t + (1 - t) * t ^ (3 / 2 : ℝ))

/-- Proposition 7.1 in the degree range `P`. Merged records are `obs X W E` with `X` feasible, and the
blue set is `B ⊆ W`. In (ii) the first record is `obs X S E` and `B` is the second round. -/
def BlockTestsOn (P : ℕ → ℝ → Prop) : Prop :=
  ∃ (C T : ℝ) (A : ℕ), 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ), 0 < t → t ≤ T →
    Sys G d lam 1 → OrdOK d t Ω → P d t →
    ∃ (M : ℕ) (Vf : St V → Rec V → Finset V → Prop) (ρ : Rec V → St V → Fin M → ℝ)
      (c : Rec V → St V → Fin M → V → ℝ),
      (∀ Q, Nontop G Q → ∀ X (W E : Finset V), hcW G lam X ≠ 0 →
        ∑ B ∈ W.powerset, bern (betaB t) W B *
          (if EQ G d Ω t (act G lam (rt t) (obs X (W \ B) E)) Q ∧ ¬Vf Q (obs X W E) B
            then 1 else 0) ≤ Real.exp (-t ^ (-1 / 4 : ℝ))) ∧
      (∀ Q, Nontop G Q → ∀ X (S E : Finset V), hcW G lam X ≠ 0 →
        EQ G d Ω t (act G lam (rt t) (obs X S E)) Q →
        UQ t (occ (hc G (act G lam (rt t) (obs X S E)))) (ρ (obs X S E) Q) (c (obs X S E) Q) X
          ≤ del t ^ 2 →
        ∑ B ∈ Sᶜ.powerset, bern (t ^ (3 / 2 : ℝ)) Sᶜ B *
          (if Vf Q (obs X (S ∪ B) E) B then 1 else 0) ≤ √t / 2) ∧
      ∀ X (S E : Finset V), hcW G lam X ≠ 0 →
        TestFamily G d Ω t (act G lam (rt t) (obs X S E)) C A (ρ (obs X S E)) (c (obs X S E))

/-- Proposition 7.1. -/
def BlockTests : Prop := BlockTestsOn fun _ _ => True

/-- What Sections 8 and 9 prove: nonnegative scores `f` of the sites of a merged record with the two
bounds (7.13), and (7.4) for the event (7.14) that the blue score is too small. -/
def BlockScoresOn (P : ℕ → ℝ → Prop) : Prop :=
  ∃ (C T : ℝ) (A : ℕ), 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ), 0 < t → t ≤ T →
    Sys G d lam 1 → OrdOK d t Ω → P d t →
    ∃ (M : ℕ) (f : St V → Rec V → V → ℝ) (ρ : Rec V → St V → Fin M → ℝ)
      (c : Rec V → St V → Fin M → V → ℝ),
      (∀ Q Y z, 0 ≤ f Q Y z ∧ f Q Y z ≤ C * t * (del t)⁻¹ ^ A) ∧
      (∀ Q, Nontop G Q → ∀ X (W E B : Finset V), hcW G lam X ≠ 0 → B ⊆ W →
        EQ G d Ω t (act G lam (rt t) (obs X (W \ B) E)) Q →
        ∑ z ∈ W \ B, f Q (obs X W E) z ≤ 2 * (aa d - 1000 * del t) * al t) ∧
      (∀ Q, Nontop G Q → ∀ X (S E : Finset V), hcW G lam X ≠ 0 →
        EQ G d Ω t (act G lam (rt t) (obs X S E)) Q →
        UQ t (occ (hc G (act G lam (rt t) (obs X S E)))) (ρ (obs X S E) Q) (c (obs X S E) Q) X
          ≤ del t ^ 2 →
        ∑ B ∈ Sᶜ.powerset, bern (t ^ (3 / 2 : ℝ)) Sᶜ B *
          (if ∑ z ∈ B, f Q (obs X (S ∪ B) E) z <
              2 * (aa d - 500 * del t) * (1 - t) * t ^ (3 / 2 : ℝ) * mB t then 1 else 0)
            ≤ √t / 2) ∧
      ∀ X (S E : Finset V), hcW G lam X ≠ 0 →
        TestFamily G d Ω t (act G lam (rt t) (obs X S E)) C A (ρ (obs X S E)) (c (obs X S E))

/-- The scores of Section 8, for `d ≤ δ^{-2}`. -/
def ModerateScores : Prop := BlockScoresOn fun d t => (d : ℝ) ≤ (del t)⁻¹ ^ 2

/-- The scores of Section 9, for `d > δ^{-2}`. -/
def HighScores : Prop := BlockScoresOn fun d t => (del t)⁻¹ ^ 2 < (d : ℝ)

/-- The deviation bound (7.12) for independent coins of density `u`. -/
def CoinDeviation : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V) (u b s : ℝ)
    (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b →
      (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      ∑ B ∈ A.powerset, bern u A B *
        (if s ≤ |f B - ∑ B' ∈ A.powerset, bern u A B' * f B'| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s)))

/-- Lemma 7.2, for any report parameter `r` and second density `θ ≤ 1/2`. -/
def SecondRoundMean : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r θ : ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
    0 < r → r ≤ 1 → 0 ≤ θ → θ ≤ 1 / 2 → ∀ (X₀ : V → Bool) (S E : Finset V), ν X₀ ≠ 0 →
      let Y := obs X₀ S E; let μ := hc G lam; let D := kl (post ν r Y) (post μ r Y)
      ∃ u v : V → ℝ, (∀ i, disc ν μ r Y i - fresh ν r θ Y (fun X B => disc ν μ r (Y.add X B) i) =
          u i + v i) ∧ (∀ i, lam i = 0 → u i = 0) ∧
        ∑ i, u i ^ 2 / lam i ≤ C * θ ^ 2 / r ^ 3 * D ∧ ∑ i, |v i| ≤ C * θ / r * D

/-- Lemma 7.3 for one conditional law. The set `Cs` of costly queries enters only through the lower
bound (7.7) for the mean of each test under `ξ`. -/
def OccupationDeficit : Prop :=
  ∀ (C₀ C : ℝ) (A : ℕ), 0 < C₀ → 0 < C → ∃ (C' T : ℝ) (A' : ℕ), 0 < C' ∧ 0 < T ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ)
      (ξ : (V → Bool) → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ), 0 < t → t ≤ T → Sys G d ℓ 1 →
      SubLaw (hcW G ℓ) ξ → IsOrd Ω →
      ∀ (M : ℕ) (ρ : St V → Fin M → ℝ) (c : St V → Fin M → V → ℝ), TestFamily G d Ω t ℓ C A ρ c →
      ∀ Cs : Set (St V), (∀ Q ∈ Cs, del t ^ 2 * √t / 2 ≤
          ∑ X, ξ X * UQ t (occ (hc G ℓ)) (ρ Q) (c Q) X) →
      ∀ b : V → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ C₀ / d) →
        ∑ i, b i * prefSum G d Ω t (fun Q => if Q ∈ Cs then 1 else 0) i ≤
          C' * (del t)⁻¹ ^ A' / √t * kl ξ (hc G ℓ)

/-- Proposition 7.4. -/
def BadRowCost : Prop :=
  ∃ (C T : ℝ) (A : ℕ), 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ),
    0 < t → t ≤ T → Sys G d lam 1 → SubLaw (hcW G lam) ν → OrdOK d t Ω →
      recE ν t (rt t) (fun Y =>
        ∑ i with act G lam (rt t) Y i ≠ 0 ∧ BadRow G d Ω t (act G lam (rt t) Y) i,
          berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i)) ≤
        C * (del t)⁻¹ ^ A / √t * FF G lam ν t

/-! ## Section 8: the candidates of a regular query -/

/-- Lemma 8.1: the marginals of the candidates of a regular query, and the loss of derivative mass when
one of them is observed. -/
def CandidateLemma : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ρ₀ : V → Ord V) (F : Finset V) (Q : St V) (t : ℝ), 0 < t → t ≤ T →
    Sys G d lam 1 → (d : ℝ) ≤ (del t)⁻¹ ^ 2 → Nontop G Q →
    1 - 2 * del t ^ 220 ≤ regMass G d t lam F Q → ∀ z ∈ cand G d t F Q,
      |occ (hc G (freeAct lam (rt t) F)) z - 1 / (d + 1)| ≤ del t ^ 2 / d ∧
      ∀ (s : Bool) (h : V → ℝ), (∀ v, |h v| ≤ rt t / 2) → ∀ k, RB d t + 2 ≤ k →
        wS d t s ≤
          1 - Z G (detOrd ρ₀) (fld (freeAct lam (rt t) (pinFree G F z s)) h) k Q ^ 2

end CriticalMixing.HardCoreUpper
