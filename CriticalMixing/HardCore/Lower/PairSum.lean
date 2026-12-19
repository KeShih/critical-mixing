import CriticalMixing.HardCore.Lower.Pairing

/-!
# The probability that a pairing separates two sets

Summing `card_image` over the possible images `U` of `A` that avoid `B`, grouped by `card (A ∩ U) = 2a`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

variable {β : Type*} [Fintype β] [DecidableEq β] {h : ℕ}

/-- The sets of size `K` avoiding `B` and meeting `A` in `r` points. -/
def imgs (A B : Finset β) (K r : ℕ) : Finset (Finset β) :=
  univ.filter fun U => U.card = K ∧ (A ∩ U).card = r ∧ Disjoint U B

lemma card_imgs (A B : Finset β) {K r : ℕ} (hr : r ≤ K) :
    (imgs A B K r).card = (A \ B).card.choose r * ((A ∪ B)ᶜ).card.choose (K - r) := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_nbij' (fun U => (U ∩ A, U \ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [imgs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hU
    obtain ⟨h1, h2, h3⟩ := hU
    have h4 := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm A U] at h2
    simp only [mem_coe, mem_product, mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, h2⟩, fun x hx => ?_, by omega⟩
    · have hx' := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hx'.2, Finset.disjoint_left.mp h3 hx'.1⟩
    · have hx' := Finset.mem_sdiff.mp hx
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      exact ⟨hx'.2, Finset.disjoint_left.mp h3 hx'.1⟩
  · rintro ⟨P, R⟩ hp
    simp only [mem_coe, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hP, hP'⟩, hR, hR'⟩ := hp
    have kP : ∀ x ∈ P, x ∈ A ∧ x ∉ B := fun x hx => Finset.mem_sdiff.mp (hP hx)
    have kR : ∀ x ∈ R, x ∉ A ∧ x ∉ B := fun x hx => by
      have := hR hx; rwa [Finset.mem_compl, Finset.mem_union, not_or] at this
    have hd : Disjoint P R := Finset.disjoint_left.mpr fun x h1 h2 => (kR x h2).1 (kP x h1).1
    simp only [imgs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd]; omega
    · have : A ∩ (P ∪ R) = P := by
        ext x; have := kP x; have := kR x; simp; tauto
      rw [this, hP']
    · rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (kP x hx).2
      · exact (kR x hx).2
  · intro U _
    ext x; simp; tauto
  · rintro ⟨P, R⟩ hp
    simp only [mem_coe, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hP, -⟩, hR, -⟩ := hp
    have kP : ∀ x ∈ P, x ∈ A ∧ x ∉ B := fun x hx => Finset.mem_sdiff.mp (hP hx)
    have kR : ∀ x ∈ R, x ∉ A ∧ x ∉ B := fun x hx => by
      have := hR hx; rwa [Finset.mem_compl, Finset.mem_union, not_or] at this
    refine Prod.ext ?_ ?_
    · ext x; have := kP x; have := kR x; simp; tauto
    · ext x; have := kP x; have := kR x; simp; tauto

/-- The number of bijections mapping `A` onto a given set meeting it in `2a` points. -/
def cntN (h a b : ℕ) : ℕ :=
  h.choose a * ((h - a).choose b * 2 ^ b) * ((2 * a)! * b ! * (b ! * (2 * (h - a - b))!))

lemma sum_even_range (K : ℕ) (f : ℕ → ℕ) (hf : ∀ r, Odd r → f r = 0) :
    ∑ r ∈ range (K + 1), f r = ∑ a ∈ range (K / 2 + 1), f (2 * a) := by
  have : ∑ a ∈ range (K / 2 + 1), f (2 * a)
      = ∑ r ∈ (range (K / 2 + 1)).image (fun a => 2 * a), f r := by
    rw [Finset.sum_image]; intro x _ y _ hxy; simpa using hxy
  rw [this]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range] at ha ⊢; omega
  · intro r hr hr'
    refine hf r ?_
    by_contra ho
    rw [Nat.not_odd_iff_even] at ho
    obtain ⟨a, ha⟩ := ho
    refine hr' (Finset.mem_image.mpr ⟨a, ?_, by omega⟩)
    rw [Finset.mem_range] at hr ⊢; omega

/-- **The separation count.** -/
theorem card_separated (hβ : Fintype.card β = 2 * h) (A B : Finset β) (hA : A.card ≤ h) :
    ((univ : Finset (Fin h × Bool ≃ β)).filter
        fun e => Disjoint (A.map (pr e).toEmbedding) B).card
      = ∑ a ∈ range (A.card / 2 + 1), cntN h a (A.card - 2 * a) *
          ((A \ B).card.choose (2 * a) * ((A ∪ B)ᶜ).card.choose (A.card - 2 * a)) := by
  set K := A.card with hK
  set E := (univ : Finset (Fin h × Bool ≃ β)).filter
    fun e => Disjoint (A.map (pr e).toEmbedding) B with hE
  have h1 : E.card = ∑ r ∈ range (K + 1), ∑ U ∈ imgs A B K r,
      ((univ : Finset (Fin h × Bool ≃ β)).filter fun e => A.map (pr e).toEmbedding = U).card := by
    have e1 : E.card = ∑ r ∈ range (K + 1),
        (E.filter fun e => (A ∩ A.map (pr e).toEmbedding).card = r).card := by
      refine Finset.card_eq_sum_card_fiberwise fun e _ => ?_
      rw [mem_coe, Finset.mem_range]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A)
        (s₂ := A.map (pr e).toEmbedding))
      omega
    rw [e1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => A.map (pr e).toEmbedding)
      (t := imgs A B K r)]
    · refine Finset.sum_congr rfl fun U hU => ?_
      congr 1
      simp only [imgs, mem_filter, mem_univ, true_and] at hU
      ext e
      simp only [hE, mem_filter, mem_univ, true_and]
      constructor
      · exact fun H => H.2
      · rintro rfl; exact ⟨⟨hU.2.2, hU.2.1⟩, rfl⟩
    · intro e he
      simp only [hE, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
      simp only [imgs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨Finset.card_map _, he.2, he.1⟩
  rw [h1, sum_even_range]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have h2a : 2 * a ≤ K := by omega
    rw [Finset.sum_congr rfl (g := fun _ => cntN h a (K - 2 * a)), Finset.sum_const, card_imgs A B h2a,
      smul_eq_mul, mul_comm]
    intro U hU
    simp only [imgs, mem_filter, mem_univ, true_and] at hU
    have e1 := Finset.card_sdiff_add_card_inter A U
    have e2 := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm U A] at e2
    exact card_image hβ hU.2.1 (b := K - 2 * a) (by omega) (by omega)
      (c := h - a - (K - 2 * a)) (by omega)
  · intro r hr
    refine Finset.sum_eq_zero fun U hU => card_image_odd ?_
    simp only [imgs, mem_filter, mem_univ, true_and] at hU
    rw [hU.2.1]; exact hr

end CriticalMixing.HCLower
