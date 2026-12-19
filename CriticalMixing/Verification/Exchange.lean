import CriticalMixing.Verification.Component
import CriticalMixing.Ising.Upper.LocalBounds

/-! An exchange of the component between two independent samples compares second moments. -/
noncomputable section
open Finset Function
open CriticalMixing IsingUpper
open scoped Classical
namespace MixingAudit.Join

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset V} {G K : SimpleGraph V}
variable {a b : V} {Δ : ℕ}

def mix (S : Finset V) (x y : V → Bool) (i : V) := if i ∈ S then x i else y i

def exchange (S : Finset V) (p : (V → Bool) × (V → Bool)) :=
  (mix S p.2 p.1, mix S p.1 p.2)

omit [Fintype V] in
lemma twice (S : Finset V) : Involutive (exchange S) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [exchange, mix, h]

omit [Fintype V] in
lemma total_mix (S : Finset V) (x y : V → Bool) : total S (mix S x y) = total S x :=
  sum_congr rfl fun i hi => by simp [mix, hi]

abbrev E (β : ℝ) (G : SimpleGraph V) (x : V → Bool) := energy (fun _ => β) G x

omit [DecidableEq V] in
lemma E_transfer {x y : V → Bool} (β : ℝ)
    (h : ∀ i, y i ≠ x i → ∀ j, K.Adj i j ↔ G.Adj i j) :
    E β K y - E β K x = E β G y - E β G x := by
  let d (e : Sym2 V) := β * bond y e - β * bond x e
  have h₀ : ∀ e, d e ≠ 0 → (e ∈ K.edgeFinset ↔ e ∈ G.edgeFinset) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro hne
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeSet]
      by_cases hi : y i = x i
      · have hj : y j ≠ x j := by
          intro hj; apply hne; simp [d, bond, hi, hj]
        exact ⟨fun e => ((h j hj i).mp e.symm).symm, fun e => ((h j hj i).mpr e.symm).symm⟩
      · exact h i hi j
  have ht : (K.edgeFinset.filter fun e => d e ≠ 0) = G.edgeFinset.filter fun e => d e ≠ 0 := by
    ext e
    by_cases hd : d e = 0
    · simp [hd]
    · simp [hd, h₀ e hd]
  unfold E energy
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  change (∑ e ∈ K.edgeFinset, d e) = ∑ e ∈ G.edgeFinset, d e
  have hh (F : Finset (Sym2 V)) : (∑ e ∈ F, d e) = ∑ e ∈ F with d e ≠ 0, d e := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by by_cases h' : d e = 0 <;> simp [h']
  exact (hh K.edgeFinset).trans (by rw [ht, ← hh])

lemma E_exchange (h : Closed G S) (β : ℝ) (x y : V → Bool) :
    E β G x + E β G y = E β G (mix S y x) + E β G (mix S x y) := by
  unfold E energy
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have h' : j ∈ S ↔ i ∈ S := ⟨fun hj => h hj he.symm, fun hi => h hi he⟩
    by_cases hi : i ∈ S <;> simp [bond, mix, h', hi, add_comm]

omit [DecidableEq V] in
lemma E_change (hΔ : 3 ≤ Δ) (h : G.maxDegree ≤ Δ) {x y : V → Bool} {i : V}
    (he : ∀ j, j ≠ i → y j = x j) :
    E (betaC Δ) G x ≤ E (betaC Δ) G y + 6 := by
  refine (energy_flip_le G h (betaC Δ) he).trans (add_le_add_right ?_ _)
  rw [abs_of_nonneg (betaC_nonneg hΔ)]
  linarith [(IsingDense.beta_bounds hΔ).2.1]

lemma E_compare (hΔ : 3 ≤ Δ) (hg : G.maxDegree ≤ Δ) (hk : K.maxDegree ≤ Δ)
    (hs : ∀ i ∈ S, i ≠ a → i ≠ b → ∀ j, K.Adj i j ↔ G.Adj i j)
    (x y : V → Bool) :
    E (betaC Δ) K y - E (betaC Δ) K (mix S x y) ≤
      E (betaC Δ) G y - E (betaC Δ) G (mix S x y) + 24 := by
  let z := mix S x y
  let z₁ := update z a (y a)
  let z₂ := update z₁ b (y b)
  have ha (i) (h : i ≠ a) : z₁ i = z i := update_of_ne h _ _
  have hb (i) (h : i ≠ b) : z₂ i = z₁ i := update_of_ne h _ _
  have hh : E (betaC Δ) K y - E (betaC Δ) K z₂ =
      E (betaC Δ) G y - E (betaC Δ) G z₂ := by
    apply E_transfer
    intro i h
    have hi : i ≠ b := by rintro rfl; apply h; simp [z₂]
    rw [hb i hi] at h
    have hi' : i ≠ a := by rintro rfl; apply h; simp [z₁]
    rw [ha i hi'] at h
    have hn : i ∈ S := by by_contra hS; apply h; simp [z, mix, hS]
    exact hs i hn hi' hi
  change E _ _ _ - E _ _ z ≤ E _ _ _ - E _ _ z + 24
  linarith only [hh, E_change hΔ hg ha, E_change hΔ hg hb,
    E_change hΔ hk (fun i h => (ha i h).symm), E_change hΔ hk (fun i h => (hb i h).symm)]

lemma weight_compare (hΔ : 3 ≤ Δ) (hg : G.maxDegree ≤ Δ) (hk : K.maxDegree ≤ Δ)
    (hc : Closed G S) (hs : ∀ i ∈ S, i ≠ a → i ≠ b → ∀ j, K.Adj i j ↔ G.Adj i j)
    (x y : V → Bool) :
    isingWeight (betaC Δ) G x * isingWeight (betaC Δ) K y ≤
      Real.exp 24 * (isingWeight (betaC Δ) G (mix S y x) * isingWeight (betaC Δ) K (mix S x y)) := by
  simp only [isingWeight_eq, ← Real.exp_add, Real.exp_le_exp]
  have hx := E_exchange hc (betaC Δ) x y
  have hy := E_compare hΔ hg hk hs x y
  unfold E at hx hy
  linarith only [hx, hy]

theorem num_le (hΔ : 3 ≤ Δ) (hg : G.maxDegree ≤ Δ) (hk : K.maxDegree ≤ Δ)
    (hc : Closed G S) (hs : ∀ i ∈ S, i ≠ a → i ≠ b → ∀ j, K.Adj i j ↔ G.Adj i j) :
    num G (betaC Δ) S * denom K (betaC Δ) ≤
      Real.exp 24 * (denom G (betaC Δ) * num K (betaC Δ) S) := by
  let F (p : (V → Bool) × (V → Bool)) := isingWeight (betaC Δ) G p.1 *
    (isingWeight (betaC Δ) K p.2 * total S p.2 ^ 2)
  let D (p : (V → Bool) × (V → Bool)) := (isingWeight (betaC Δ) G p.1 *
    total S p.1 ^ 2) * isingWeight (betaC Δ) K p.2
  have hd : ∑ p, D p ≤ Real.exp 24 * ∑ p, F p := by
    rw [← Equiv.sum_comp (twice S).toPerm F, Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    change D p ≤ Real.exp 24 * F (exchange S p)
    simp only [F, D, exchange, total_mix]
    linarith only [mul_le_mul_of_nonneg_right (weight_compare hΔ hg hk hc hs p.1 p.2)
      (sq_nonneg (total S p.1))]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hd
  unfold num denom
  simp only [F, D, ← Finset.mul_sum, ← Finset.sum_mul] at hd
  exact hd

end MixingAudit.Join
