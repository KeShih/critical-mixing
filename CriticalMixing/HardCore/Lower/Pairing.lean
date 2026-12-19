import CriticalMixing.HardCore.Lower.Cover
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# The image of a set under a uniform pairing

A uniform pairing of `β`, `card β = 2h`, is the image of the standard pairing of `Fin h × Bool` under a
uniform bijection `e`. For `card A = card U` the number of `e` with `pr e '' A = U` depends only on
`card (A ∩ U)`, and is computed by counting bijections with prescribed fibres.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

section Count

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- Bijections intertwining two colourings. -/
lemma count_equiv (f : β → ι) (g : α → ι) [Fintype {e : α ≃ β // f ∘ e = g}]
    [∀ i, Fintype {a // g a = i}] [∀ i, Fintype {b // f b = i}] :
    Fintype.card {e : α ≃ β // f ∘ e = g} =
      if ∀ i, Fintype.card {a // g a = i} = Fintype.card {b // f b = i}
      then ∏ i, (Fintype.card {b // f b = i})! else 0 := by
  split_ifs with h
  · let e0 : α ≃ β := Equiv.ofFiberEquiv fun i => Fintype.equivOfCardEq (h i)
    have he0 : f ∘ e0 = g := funext fun a => Equiv.ofFiberEquiv_map _ a
    have key : ∏ i, (Fintype.card {b // f b = i})!
        = Fintype.card {g : Equiv.Perm β // f ∘ g = f} := by
      refine Eq.trans ?_ (DomMulAct.stabilizer_card f).symm
      exact Finset.prod_congr rfl fun i _ => by congr!
    rw [key]
    refine Fintype.card_congr ⟨fun e => ⟨e0.symm.trans e.1, ?_⟩, fun p => ⟨e0.trans p.1, ?_⟩, ?_, ?_⟩
    · funext b
      have h1 := congrFun e.2 (e0.symm b)
      have h2 := congrFun he0 (e0.symm b)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
      simp [h1, h2]
    · funext a
      have h1 := congrFun p.2 (e0 a)
      have h2 := congrFun he0 a
      simp only [Function.comp_apply] at h1 h2
      simp [h1, h2]
    · intro e; ext a; simp
    · intro p; ext b; simp
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun e => h fun i => ?_⟩
    refine Fintype.card_congr ⟨fun a => ⟨e.1 a.1, ?_⟩, fun b => ⟨e.1.symm b.1, ?_⟩, ?_, ?_⟩
    · exact (congrFun e.2 a.1).trans a.2
    · have := congrFun e.2 (e.1.symm b.1)
      rw [← this]; simpa using b.2
    · intro a; simp
    · intro b; simp

end Count

variable {β : Type*} [Fintype β] [DecidableEq β] {h : ℕ}

/-- The standard pairing. -/
def flipB (h : ℕ) : Equiv.Perm (Fin h × Bool) := swapSide h

lemma flipB_invol (p : Fin h × Bool) : flipB h (flipB h p) = p := by
  show ((p.1, !(!p.2)) : Fin h × Bool) = p
  simp

/-- The pairing carried by a bijection. -/
def pr (e : Fin h × Bool ≃ β) : Equiv.Perm β := (e.symm.trans (flipB h)).trans e

lemma pr_apply (e : Fin h × Bool ≃ β) (p : Fin h × Bool) : pr e (e p) = e (flipB h p) := by
  simp [pr]

lemma pr_invol (e : Fin h × Bool ≃ β) : Function.Involutive (pr e) := by
  intro x
  obtain ⟨p, rfl⟩ := e.surjective x
  rw [pr_apply, pr_apply, flipB_invol]

/-- The colours of a point: membership in `A` and in `U`. -/
def colB (A U : Finset β) (x : β) : Bool × Bool := (decide (x ∈ A), decide (x ∈ U))

/-- The colours of a half-edge: occupation of the point and of its partner. -/
def colP (σ : Fin h × Bool → Bool) (p : Fin h × Bool) : Bool × Bool := (σ p, σ (flipB h p))

lemma col_iff (e : Fin h × Bool ≃ β) (A U : Finset β) :
    A.map (pr e).toEmbedding = U ↔ ∃ σ : Fin h × Bool → Bool, colB A U ∘ e = colP σ := by
  have key : ∀ p, e p ∈ A.map (pr e).toEmbedding ↔ e (flipB h p) ∈ A := by
    intro p
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, hxp⟩
      have : pr e (e p) = x := by
        rw [← hxp]; exact pr_invol e x
      rw [← pr_apply, this]; exact hx
    · intro hp
      exact ⟨e (flipB h p), hp, by rw [← pr_apply]; exact pr_invol e (e p)⟩
  constructor
  · intro H
    refine ⟨fun p => decide (e p ∈ A), funext fun p => ?_⟩
    simp only [Function.comp_apply, colB, colP, Prod.mk.injEq, true_and, decide_eq_decide]
    rw [← H]; exact key p
  · rintro ⟨σ, hσ⟩
    ext x
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [key]
    have h1 := congrFun hσ p
    have h2 := congrFun hσ (flipB h p)
    simp only [Function.comp_apply, colB, colP, Prod.mk.injEq, flipB_invol] at h1 h2
    have : decide (e (flipB h p) ∈ A) = decide (e p ∈ U) := by rw [h2.1, h1.2]
    exact decide_eq_decide.mp this

/-- The number of bijections whose pairing maps `A` onto `U`, as a sum over occupations. -/
lemma card_image_eq (A U : Finset β) :
    ((univ : Finset (Fin h × Bool ≃ β)).filter fun e => A.map (pr e).toEmbedding = U).card
      = ∑ σ : Fin h × Bool → Bool, Fintype.card {e : Fin h × Bool ≃ β // colB A U ∘ e = colP σ} := by
  have : ((univ : Finset (Fin h × Bool ≃ β)).filter fun e => A.map (pr e).toEmbedding = U)
      = (univ : Finset (Fin h × Bool → Bool)).biUnion
        fun σ => univ.filter fun e : Fin h × Bool ≃ β => colB A U ∘ e = colP σ := by
    ext e; simp [col_iff]
  rw [this, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.card_subtype]
  · intro σ _ τ _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    simp only [mem_filter, mem_univ, true_and] at he he'
    apply hst
    have := he.symm.trans he'
    funext p
    exact congrArg Prod.fst (congrFun this p)

lemma card_fibB (A U : Finset β) :
    Fintype.card {x // colB A U x = (true, true)} = (A ∩ U).card ∧
    Fintype.card {x // colB A U x = (true, false)} = (A \ U).card ∧
    Fintype.card {x // colB A U x = (false, true)} = (U \ A).card ∧
    Fintype.card {x // colB A U x = (false, false)} = ((A ∪ U)ᶜ).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Fintype.card_subtype]
    congr 1; ext x; simp [colB, and_comm]

lemma card_prod_bool (P : Fin h × Bool → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun i => P (i, true)).card +
      (univ.filter fun i => P (i, false)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

lemma card_fibP (S T : Finset (Fin h)) :
    let σ := (pairEquiv h).symm (S, T)
    Fintype.card {p // colP σ p = (true, true)} = 2 * (S ∩ T).card ∧
    Fintype.card {p // colP σ p = (true, false)} = (S \ T).card + (T \ S).card ∧
    Fintype.card {p // colP σ p = (false, true)} = (T \ S).card + (S \ T).card ∧
    Fintype.card {p // colP σ p = (false, false)} = 2 * ((S ∪ T)ᶜ).card := by
  intro σ
  have h1 : ∀ i, colP σ (i, true) = (decide (i ∈ S), decide (i ∈ T)) := fun i => rfl
  have h2 : ∀ i, colP σ (i, false) = (decide (i ∈ T), decide (i ∈ S)) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Fintype.card_subtype, card_prod_bool]
    simp only [h1, h2, two_mul]
    congr 1 <;> · congr 1; ext x; simp [and_comm]

/-- Pairs of sets with prescribed overlap and symmetric difference. -/
lemma card_pairs (a b : ℕ) :
    ((univ : Finset (Finset (Fin h) × Finset (Fin h))).filter fun p =>
      (p.1 ∩ p.2).card = a ∧ (p.1 \ p.2).card + (p.2 \ p.1).card = b).card
      = h.choose a * ((h - a).choose b * 2 ^ b) := by
  let X : Finset ((_ : Finset (Fin h)) × (_ : Finset (Fin h)) × Finset (Fin h)) :=
    (powersetCard a univ).sigma fun F => (powersetCard b (univ \ F)).sigma fun G => G.powerset
  have hX : X.card = h.choose a * ((h - a).choose b * 2 ^ b) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => (h - a).choose b * 2 ^ b)]
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro F hF
      rw [Finset.mem_powersetCard] at hF
      rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 2 ^ b)]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_sdiff_of_subset hF.1, hF.2,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro G hG
        rw [Finset.mem_powersetCard] at hG
        rw [Finset.card_powerset, hG.2]
  rw [← hX]
  refine Finset.card_nbij' (fun p => ⟨p.1 ∩ p.2, (p.1 \ p.2) ∪ (p.2 \ p.1), p.1 \ p.2⟩)
    (fun x => (x.1 ∪ x.2.2, x.1 ∪ (x.2.1 \ x.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [X, mem_coe, mem_sigma, mem_powersetCard, mem_powerset]
    refine ⟨⟨subset_univ _, hp.1⟩, ⟨?_, ?_⟩, subset_union_left⟩
    · intro x; simp; tauto
    · rw [Finset.card_union_of_disjoint, hp.2]
      rw [Finset.disjoint_left]; intro x; simp; tauto
  · rintro ⟨F, G, G1⟩ hx
    simp only [X, mem_coe, mem_sigma, mem_powersetCard, mem_powerset] at hx
    obtain ⟨⟨-, hF⟩, ⟨hG, hG'⟩, hG1⟩ := hx
    have hd : ∀ x ∈ G, x ∉ F := fun x hx => (Finset.mem_sdiff.mp (hG hx)).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have e1 : (F ∪ G1) ∩ (F ∪ G \ G1) = F := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    have e2 : (F ∪ G1) \ (F ∪ G \ G1) = G1 := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    have e3 : (F ∪ G \ G1) \ (F ∪ G1) = G \ G1 := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    rw [e1, e2, e3, Finset.card_sdiff_of_subset hG1]
    have := Finset.card_le_card hG1
    exact ⟨hF, by omega⟩
  · rintro ⟨S, T⟩ -
    ext x <;> simp; tauto
  · rintro ⟨F, G, G1⟩ hx
    simp only [X, mem_coe, mem_sigma, mem_powersetCard, mem_powerset] at hx
    obtain ⟨⟨-, hF⟩, ⟨hG, hG'⟩, hG1⟩ := hx
    have hd : ∀ x ∈ G, x ∉ F := fun x hx => (Finset.mem_sdiff.mp (hG hx)).2
    have e1 : (F ∪ G1) ∩ (F ∪ G \ G1) = F := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    have e2 : (F ∪ G1) \ (F ∪ G \ G1) = G1 := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    have e3 : (F ∪ G \ G1) \ (F ∪ G1) = G \ G1 := by
      ext x; have := hd x; have := @hG1 x; simp; tauto
    simp only [e1, e2, e3]
    rw [Finset.union_sdiff_of_subset hG1]

/-- The number of bijections with `pr e '' A = U` when `card (A ∩ U) = 2a`, `card (A \ U) = b`. -/
lemma card_image (hβ : Fintype.card β = 2 * h) {A U : Finset β} {a b c : ℕ}
    (h1 : (A ∩ U).card = 2 * a) (h2 : (A \ U).card = b) (h3 : (U \ A).card = b)
    (hh : a + b + c = h) :
    ((univ : Finset (Fin h × Bool ≃ β)).filter fun e => A.map (pr e).toEmbedding = U).card
      = h.choose a * ((h - a).choose b * 2 ^ b) * ((2 * a)! * b ! * (b ! * (2 * c)!)) := by
  have h4 : ((A ∪ U)ᶜ).card = 2 * c := by
    have e1 := Finset.card_sdiff_add_card_inter A U
    have e2 := Finset.card_union_add_card_inter A U
    have e3 := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm U A] at e3
    rw [Finset.card_compl, hβ]
    omega
  obtain ⟨f1, f2, f3, f4⟩ := card_fibB A U
  rw [card_image_eq, ← (pairEquiv h).symm.sum_comp, ← card_pairs a b, Finset.card_filter,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨S, T⟩ := p
  obtain ⟨g1, g2, g3, g4⟩ := card_fibP S T
  rw [count_equiv]
  have hprod : ∏ i : Bool × Bool, (Fintype.card {b // colB A U b = i})!
      = (2 * a)! * b ! * (b ! * (2 * c)!) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    rw [f1, f2, f3, f4, h1, h2, h3, h4]
  rw [hprod, ite_mul, one_mul, zero_mul]
  refine if_congr ?_ rfl rfl
  have e1 := Finset.card_union_add_card_inter S T
  have e2 := Finset.card_sdiff_add_card_inter S T
  have e3 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at e3
  have e4 := Finset.card_compl (S ∪ T)
  have e5 := Finset.card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at e4 e5
  constructor
  · intro H
    have k1 := H (true, true)
    have k2 := H (true, false)
    rw [f1, g1, h1] at k1
    rw [f2, g2, h2] at k2
    simp only
    omega
  · rintro ⟨k1, k2⟩ ⟨x, y⟩
    simp only at k1 k2
    cases x <;> cases y
    · rw [f4, g4, h4]; omega
    · rw [f3, g3, h3]; omega
    · rw [f2, g2, h2]; omega
    · rw [f1, g1, h1]; omega

/-- No pairing maps `A` onto a set meeting it in an odd number of points. -/
lemma card_image_odd {A U : Finset β} (h1 : Odd (A ∩ U).card) :
    ((univ : Finset (Fin h × Bool ≃ β)).filter fun e => A.map (pr e).toEmbedding = U).card = 0 := by
  obtain ⟨f1, -, -, -⟩ := card_fibB A U
  rw [card_image_eq, ← (pairEquiv h).symm.sum_comp]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨S, T⟩ := p
  obtain ⟨g1, -, -, -⟩ := card_fibP S T
  rw [count_equiv, ite_eq_right]
  intro H
  have k1 := H (true, true)
  rw [f1, g1] at k1
  rw [← k1] at h1
  exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) h1

end CriticalMixing.HCLower
