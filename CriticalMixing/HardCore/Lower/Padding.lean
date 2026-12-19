import CriticalMixing.HardCore.Lower.Cover

/-!
# Padding to `n` vertices and maximum degree exactly `Δ`

A star with `Δ` leaves and isolated vertices are added. The weight is a product, so neither the law of the
imbalance nor the bound on the Dirichlet form is affected.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical

namespace CriticalMixing.HCLower

/-- The star with centre `0` and leaves `1, …, D` on `Fin r`, the other vertices being isolated. -/
def star (r D : ℕ) : SimpleGraph (Fin r) where
  Adj i j := (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ D) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ D)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

lemma star_degree_le {r D : ℕ} (hD : 1 ≤ D) (i : Fin r) : (star r D).degree i ≤ D := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : i.val = 0
  · have : ((star r D).neighborFinset i).image Fin.val ⊆ Finset.Icc 1 D := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [SimpleGraph.mem_neighborFinset] at hj
      rcases hj with h | h
      · exact Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩
      · omega
    have h1 := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h1
    omega
  · have : ((star r D).neighborFinset i).image Fin.val ⊆ {0} := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [SimpleGraph.mem_neighborFinset] at hj
      rcases hj with h | h
      · omega
      · simp [h.1]
    have h1 := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_singleton] at h1
    omega

lemma le_star_degree {r D : ℕ} (h : D < r) : D ≤ (star r D).degree ⟨0, by omega⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : Finset.Icc 1 D ⊆ ((star r D).neighborFinset ⟨0, by omega⟩).image Fin.val := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    refine Finset.mem_image.mpr ⟨⟨x, by omega⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact Or.inl ⟨rfl, hx.1, hx.2⟩
  have h1 := Finset.card_le_card this
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h1
  omega

lemma star_maxDegree {r D : ℕ} (hD : 1 ≤ D) (h : D < r) : (star r D).maxDegree = D :=
  le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (star_degree_le hD))
    ((le_star_degree h).trans (SimpleGraph.degree_le_maxDegree _ _))

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- The disjoint union of two graphs. -/
def dsum (G : SimpleGraph U) (H : SimpleGraph W) : SimpleGraph (U ⊕ W) where
  Adj x y := (∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ G.Adj a b) ∨
    (∃ a b, x = Sum.inr a ∧ y = Sum.inr b ∧ H.Adj a b)
  symm := ⟨by
    rintro x y (⟨a, b, h1, h2, h⟩ | ⟨a, b, h1, h2, h⟩)
    · exact Or.inl ⟨b, a, h2, h1, h.symm⟩
    · exact Or.inr ⟨b, a, h2, h1, h.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨a, b, h1, h2, h⟩ | ⟨a, b, h1, h2, h⟩)
    · rw [h1] at h2; cases h2; exact G.loopless.irrefl _ h
    · rw [h1] at h2; cases h2; exact H.loopless.irrefl _ h⟩

lemma dsum_degree_inl (G : SimpleGraph U) (H : SimpleGraph W) (a : U) :
    (dsum G H).degree (Sum.inl a) = G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : (dsum G H).neighborFinset (Sum.inl a)
      = (G.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
    constructor
    · rintro (⟨a', b, h1, rfl, h⟩ | ⟨a', b, h1, rfl, h⟩)
      · cases h1; exact ⟨b, by rwa [SimpleGraph.mem_neighborFinset], rfl⟩
      · cases h1
    · rintro ⟨b, hb, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact Or.inl ⟨a, b, rfl, rfl, hb⟩
  rw [this, Finset.card_map]

lemma dsum_degree_inr (G : SimpleGraph U) (H : SimpleGraph W) (a : W) :
    (dsum G H).degree (Sum.inr a) = H.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : (dsum G H).neighborFinset (Sum.inr a)
      = (H.neighborFinset a).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
    constructor
    · rintro (⟨a', b, h1, rfl, h⟩ | ⟨a', b, h1, rfl, h⟩)
      · cases h1
      · cases h1; exact ⟨b, by rwa [SimpleGraph.mem_neighborFinset], rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact Or.inr ⟨a, b, rfl, rfl, hb⟩
  rw [this, Finset.card_map]

lemma dsum_weight (a : ℝ) (G : SimpleGraph U) (H : SimpleGraph W) (σ : U ⊕ W → Bool) :
    hardCoreWeight a (dsum G H) σ =
      hardCoreWeight a G (σ ∘ Sum.inl) * hardCoreWeight a H (σ ∘ Sum.inr) := by
  unfold hardCoreWeight
  have hc : (univ.filter fun v => σ v = true).card =
      (univ.filter fun v => (σ ∘ Sum.inl) v = true).card +
        (univ.filter fun v => (σ ∘ Sum.inr) v = true).card := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter, Finset.card_filter]; rfl
  have hiff : (∀ u v, (dsum G H).Adj u v → ¬(σ u = true ∧ σ v = true)) ↔
      (∀ u v, G.Adj u v → ¬((σ ∘ Sum.inl) u = true ∧ (σ ∘ Sum.inl) v = true)) ∧
        (∀ u v, H.Adj u v → ¬((σ ∘ Sum.inr) u = true ∧ (σ ∘ Sum.inr) v = true)) := by
    constructor
    · intro h
      exact ⟨fun u v huv => h _ _ (Or.inl ⟨u, v, rfl, rfl, huv⟩),
        fun u v huv => h _ _ (Or.inr ⟨u, v, rfl, rfl, huv⟩)⟩
    · rintro ⟨h1, h2⟩ u v (⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
      · exact h1 a b h
      · exact h2 a b h
  rw [hc, if_congr hiff rfl rfl, pow_add, ite_zero_mul_ite_zero]

lemma dsum_sum (a : ℝ) (G : SimpleGraph U) (H : SimpleGraph W) (F : (U → Bool) → ℝ) :
    ∑ σ, hardCoreWeight a (dsum G H) σ * F (σ ∘ Sum.inl) =
      (∑ σ, hardCoreWeight a G σ * F σ) * ∑ σ, hardCoreWeight a H σ := by
  rw [← (Equiv.sumArrowEquivProdArrow U W Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : (Equiv.sumArrowEquivProdArrow U W Bool).symm (σ, τ) ∘ Sum.inl = σ := rfl
  have h2 : (Equiv.sumArrowEquivProdArrow U W Bool).symm (σ, τ) ∘ Sum.inr = τ := rfl
  rw [dsum_weight, h1, h2]; ring

end CriticalMixing.HCLower
