import CriticalMixing.HardCore.Lower.Dirichlet

/-!
# The double cover of a pairing

`om` is an involution of the half-edges `Fin m × Fin D`. The graph `cover om` on `Fin m × Bool` joins
`(i, s)` and `(j, t)`, `s ≠ t`, when some half-edge of `i` is paired with one of `j`. Its independent sets are
the pairs `(S, T)` with `Compat om S T`.
-/

noncomputable section

open Finset

open scoped Classical

namespace CriticalMixing.HCLower

variable {m D : ℕ}

/-- No half-edge of `S` is paired with a half-edge of `T`. -/
def Compat (om : Equiv.Perm (Fin m × Fin D)) (S T : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ a, (om (i, a)).1 ∉ T

/-- The bipartite double cover of the pairing, with repeated edges merged. -/
def cover (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om) :
    SimpleGraph (Fin m × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ ∃ a, (om (x.1, a)).1 = y.1
  symm := ⟨by
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hst, a, ha⟩
    refine ⟨hst.symm, (om (i, a)).2, ?_⟩
    have : ((j, (om (i, a)).2) : Fin m × Fin D) = om (i, a) := Prod.ext ha.symm rfl
    show (om (j, (om (i, a)).2)).1 = i
    rw [this, h]⟩
  loopless := ⟨fun x hx => hx.1 rfl⟩

lemma cover_degree (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om)
    (x : Fin m × Bool) : (cover om h).degree x ≤ D := by
  have : (cover om h).neighborFinset x ⊆
      (univ : Finset (Fin D)).image fun a => ((om (x.1, a)).1, !x.2) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨hne, a, ha⟩ := hy
    refine Finset.mem_image.mpr ⟨a, mem_univ _, Prod.ext ha ?_⟩
    show (!x.2) = y.2
    cases hx : x.2 <;> cases hy' : y.2 <;> simp_all
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

/-- Configurations on the double cover are pairs of subsets of the labels. -/
def pairEquiv (m : ℕ) : (Fin m × Bool → Bool) ≃ Finset (Fin m) × Finset (Fin m) where
  toFun σ := (univ.filter fun i => σ (i, true) = true, univ.filter fun i => σ (i, false) = true)
  invFun p x := if x.2 then decide (x.1 ∈ p.1) else decide (x.1 ∈ p.2)
  left_inv σ := by
    funext ⟨i, s⟩; cases s <;> simp
  right_inv p := by
    ext i <;> simp

/-- The weight of a pair of label sets. -/
def wt (a : ℝ) (om : Equiv.Perm (Fin m × Fin D)) (S T : Finset (Fin m)) : ℝ :=
  if Compat om S T then a ^ (S.card + T.card) else 0

lemma card_occupied (σ : Fin m × Bool → Bool) :
    (univ.filter fun x => σ x = true).card
      = ((pairEquiv m σ).1).card + ((pairEquiv m σ).2).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

lemma cover_weight (a : ℝ) (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om)
    (σ : Fin m × Bool → Bool) :
    hardCoreWeight a (cover om h) σ = wt a om (pairEquiv m σ).1 (pairEquiv m σ).2 := by
  unfold hardCoreWeight wt
  rw [card_occupied]
  refine if_congr ?_ rfl rfl
  constructor
  · intro H i hi b hb
    simp only [pairEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and] at hi hb
    exact H (i, true) ((om (i, b)).1, false) ⟨by simp, b, rfl⟩ ⟨hi, hb⟩
  · rintro H ⟨i, s⟩ ⟨j, t⟩ hadj ⟨h1, h2⟩
    cases s <;> cases t
    · exact hadj.1 rfl
    · obtain ⟨-, b, hb⟩ := hadj.symm
      refine H j (by simpa [pairEquiv] using h2) b ?_
      rw [hb]; simpa [pairEquiv] using h1
    · obtain ⟨-, b, hb⟩ := hadj
      refine H i (by simpa [pairEquiv] using h1) b ?_
      rw [hb]; simpa [pairEquiv] using h2
    · exact hadj.1 rfl

/-- The sign of a vertex of the double cover. -/
def sgn (x : Fin m × Bool) : ℝ := if x.2 then 1 else -1

lemma lin_sgn (σ : Fin m × Bool → Bool) :
    lin sgn σ = ((pairEquiv m σ).1.card : ℝ) - ((pairEquiv m σ).2.card : ℝ) := by
  unfold lin sgn
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairEquiv, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false,
    one_mul, neg_one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_boole, Finset.sum_boole]
  ring

/-- The involution exchanging the two sides. -/
def swapSide (m : ℕ) : Equiv.Perm (Fin m × Bool) :=
  Function.Involutive.toPerm (fun x => (x.1, !x.2)) (fun x => by simp)

lemma swapSide_adj (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om)
    (x y : Fin m × Bool) :
    (cover om h).Adj (swapSide m x) (swapSide m y) ↔ (cover om h).Adj x y := by
  show ((!x.2) ≠ (!y.2) ∧ _) ↔ (x.2 ≠ y.2 ∧ _)
  exact and_congr (by cases x.2 <;> cases y.2 <;> simp) Iff.rfl

lemma sgn_swapSide (x : Fin m × Bool) : sgn (swapSide m x) = -sgn x := by
  show (if (!x.2) = true then (1 : ℝ) else -1) = -(if x.2 = true then 1 else -1)
  cases x.2 <;> simp

/-- Compatibility is symmetric because the pairing is an involution. -/
lemma Compat.symm {om : Equiv.Perm (Fin m × Fin D)} (h : Function.Involutive om)
    {S T : Finset (Fin m)} (H : Compat om S T) : Compat om T S := by
  intro j hj b hb
  refine H _ hb (om (j, b)).2 ?_
  have : (((om (j, b)).1, (om (j, b)).2) : Fin m × Fin D) = om (j, b) := rfl
  rw [this, h]; exact hj

lemma wt_comm (a : ℝ) {om : Equiv.Perm (Fin m × Fin D)} (h : Function.Involutive om)
    (S T : Finset (Fin m)) : wt a om S T = wt a om T S := by
  unfold wt
  rw [add_comm]
  exact if_congr ⟨fun H => H.symm h, fun H => H.symm h⟩ rfl rfl

/-- The half-edges of `S` and those of `T` fit side by side, so `|S| + |T| ≤ m`. -/
lemma Compat.card_le {om : Equiv.Perm (Fin m × Fin D)} (hD : 0 < D) {S T : Finset (Fin m)}
    (H : Compat om S T) : S.card + T.card ≤ m := by
  have hdis : Disjoint ((S ×ˢ (univ : Finset (Fin D))).map om.toEmbedding)
      (T ×ˢ (univ : Finset (Fin D))) := by
    rw [Finset.disjoint_left]
    rintro x hx hT
    obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_map.mp hx
    exact H i (Finset.mem_product.mp hi).1 b (Finset.mem_product.mp hT).1
  have := Finset.card_le_univ
    (((S ×ˢ (univ : Finset (Fin D))).map om.toEmbedding) ∪ (T ×ˢ (univ : Finset (Fin D))))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_product,
    Finset.card_product, Fintype.card_prod] at this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [← add_mul] at this
  exact Nat.le_of_mul_le_mul_right this hD

end CriticalMixing.HCLower
