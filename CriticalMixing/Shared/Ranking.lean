import CriticalMixing.Shared.Average
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The two highest ranked slots

Only the first two slots `(a, b)` of a uniform ranking matter to a walk that never turns back. The
slots at a vertex are a set `S` of `d + 1` vertices that contains the neighbors. The other elements
of `S` are dummy slots, and a path never uses them.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V]

/-- The highest ranked slot other than `u`, if the two highest ranked slots are `a` and `b`. -/
def topNext (ab : V × V) (u : V) : V := if u = ab.1 then ab.2 else ab.1

/-- The law of the two highest ranked slots of `S`. -/
def topLaw (d : ℕ) (S : Finset V) (ab : V × V) : ℝ :=
  if ab ∈ S.offDiag then 1 / ((d + 1) * d : ℝ) else 0

variable {d : ℕ} {S : Finset V}

omit [Fintype V] in
lemma topLaw_nonneg (ab : V × V) : 0 ≤ topLaw d S ab := by
  unfold topLaw; split_ifs <;> positivity

lemma sum_topLaw_mul (q : V × V → Prop) :
    ∑ ab, topLaw d S ab * (if q ab then 1 else 0) =
      ((S.offDiag.filter q).card : ℝ) / ((d + 1) * d : ℝ) := by
  have : ∀ ab, topLaw d S ab * (if q ab then 1 else 0) =
      if ab ∈ S.offDiag.filter q then 1 / ((d + 1) * d : ℝ) else 0 := by
    intro ab
    by_cases h1 : ab ∈ S.offDiag <;> by_cases h2 : q ab <;> simp [topLaw, h1, h2]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

lemma sum_topLaw (hd : 2 ≤ d) (hS : S.card = d + 1) : ∑ ab, topLaw d S ab = 1 := by
  have h := sum_topLaw_mul (d := d) (S := S) (fun _ => True)
  simp only [ite_true, mul_one, Finset.filter_true] at h
  have hd' : (0 : ℝ) < d := by positivity
  rw [h, Finset.offDiag_card, hS, show (d + 1) * (d + 1) - (d + 1) = (d + 1) * d by
    rw [Nat.mul_succ]; omega]
  push_cast
  field_simp

/-- The first step uses a given slot with probability `1 / (d + 1)`. -/
lemma topLaw_first (hd : 2 ≤ d) (hS : S.card = d + 1) {u t : V} (hu : u ∉ S) (ht : t ∈ S) :
    1 / ((d : ℝ) + 1) ≤ ∑ ab, topLaw d S ab * (if topNext ab u = t then 1 else 0) := by
  have hd' : (0 : ℝ) < d := by positivity
  rw [sum_topLaw_mul]
  have h : d ≤ (S.offDiag.filter fun ab => topNext ab u = t).card := by
    have h1 : ((S.erase t).image fun b => (t, b)) ⊆ S.offDiag.filter fun ab => topNext ab u = t := by
      intro ab hab
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hab
      obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb
      have : u ≠ t := fun h => hu (h ▸ ht)
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ht, hb2, Ne.symm hb1⟩, ?_⟩
      exact ite_eq_right this
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem ht, hS, Nat.add_sub_cancel] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (d : ℝ) ≤ ((S.offDiag.filter fun ab => topNext ab u = t).card : ℝ) := by exact_mod_cast h
  nlinarith

/-- A later step uses a given slot with probability `1 / d`. -/
lemma topLaw_step (hd : 2 ≤ d) (hS : S.card = d + 1) {u t : V} (hu : u ∈ S) (ht : t ∈ S)
    (hut : u ≠ t) :
    1 / (d : ℝ) ≤ ∑ ab, topLaw d S ab * (if topNext ab u = t then 1 else 0) := by
  have hd' : (0 : ℝ) < d := by positivity
  rw [sum_topLaw_mul]
  have h : d + 1 ≤ (S.offDiag.filter fun ab => topNext ab u = t).card := by
    have h1 : insert (u, t) ((S.erase t).image fun b => (t, b)) ⊆
        S.offDiag.filter fun ab => topNext ab u = t := by
      intro ab hab
      rcases Finset.mem_insert.1 hab with rfl | hab
      · exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hu, ht, hut⟩, ite_eq_left rfl⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hab
      obtain ⟨hb1, hb2⟩ := Finset.mem_erase.1 hb
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ht, hb2, Ne.symm hb1⟩, ite_eq_right hut⟩
    have h2 := Finset.card_le_card h1
    rwa [Finset.card_insert_of_notMem (by simp [hut.symm]),
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem ht, hS, Nat.add_sub_cancel] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (d : ℝ) + 1 ≤ ((S.offDiag.filter fun ab => topNext ab u = t).card : ℝ) := by
    exact_mod_cast h
  nlinarith

/-- After arrivals from `u` and `u'` the next slot is the same with probability at least `1 / 3`. -/
lemma topLaw_meet (hd : 2 ≤ d) (hS : S.card = d + 1) (u u' : V) :
    1 / 3 ≤ ∑ ab, topLaw d S ab * (if topNext ab u = topNext ab u' then 1 else 0) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sum_topLaw_mul]
  have h : (d - 1) * d ≤ (S.offDiag.filter fun ab => topNext ab u = topNext ab u').card := by
    have h1 : (((S.erase u).erase u').sigma fun a => S.erase a).card ≤
        (S.offDiag.filter fun ab => topNext ab u = topNext ab u').card := by
      refine Finset.card_le_card_of_injOn (fun a => (a.1, a.2)) ?_ ?_
      · rintro ⟨a, b⟩ hab
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase] at hab
        obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hab
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h3, h5, Ne.symm h4⟩, ?_⟩
        exact (ite_eq_right (Ne.symm h2)).trans (ite_eq_right (Ne.symm h1)).symm
      · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
    refine le_trans ?_ h1
    rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => d)]
    · rw [Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      have h2 := Finset.pred_card_le_card_erase (s := S) (a := u)
      have h3 := Finset.pred_card_le_card_erase (s := S.erase u) (a := u')
      omega
    · intro a ha
      rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)), hS,
        Nat.add_sub_cancel]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : ((d : ℝ) - 1) * d ≤
      ((S.offDiag.filter fun ab => topNext ab u = topNext ab u').card : ℝ) := by
    have : (((d - 1 : ℕ) : ℝ)) * d ≤
      ((S.offDiag.filter fun ab => topNext ab u = topNext ab u').card : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  nlinarith

end CriticalMixing.Shared
