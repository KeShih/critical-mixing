import CriticalMixing.HardCore.Lower.PairSum
import CriticalMixing.HardCore.Lower.Reduction

/-!
# Averaging over pairings

`BaseGood` follows from an upper bound on the average total weight and a lower bound of the same order on the
average weight of imbalance at least `(2ν)^3`. For fixed `S, T` the average is an explicit sum.
-/

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

/-- Half the number of half-edges, for `(d+1) (2ν)^4` labels. -/
def hh (d ν : ℕ) : ℕ := 8 * (d + 1) ^ 2 * ν ^ 4

/-- The number of labels. -/
abbrev mm (d ν : ℕ) : ℕ := (d + 1) * (2 * ν) ^ 4

lemma mm_mul (d ν : ℕ) : mm d ν * (d + 1) = 2 * hh d ν := by unfold hh; ring

/-- The bijections that carry the pairings. -/
abbrev Pairings (d ν : ℕ) : Type := Fin (hh d ν) × Bool ≃ Fin (mm d ν) × Fin (d + 1)

lemma card_halfedges (d ν : ℕ) : Fintype.card (Fin (mm d ν) × Fin (d + 1)) = 2 * hh d ν := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mm_mul]

instance (d ν : ℕ) : Nonempty (Pairings d ν) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [card_halfedges, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The average total weight is at most of order `ν Λ^m`. -/
def UpperAvg : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ ν : ℕ, 1 ≤ ν →
    ∑ e : Pairings d ν, ∑ S, ∑ T, wt (lam d) (pr e) S T ≤
      C * ((2 * hh d ν)! * (ν * Lam d ^ mm d ν))

/-- The average weight of large imbalance is at least of order `ν Λ^m`. -/
def LowerAvg : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ν0 : ℕ, ∀ d : ℕ, 2 ≤ d → ∀ ν : ℕ, ν0 ≤ ν →
    c * ((2 * hh d ν)! * (ν * Lam d ^ mm d ν)) ≤
      ∑ e : Pairings d ν, ∑ S, ∑ T,
        if T.card + (2 * ν) ^ 3 ≤ S.card then wt (lam d) (pr e) S T else 0

theorem baseGood_of_avg (hU : UpperAvg) (hL : LowerAvg) : BaseGood := by
  obtain ⟨C, hC, HU⟩ := hU
  obtain ⟨c, hc, ν0, HL⟩ := hL
  refine ⟨c / C, by positivity, max ν0 1, fun d hd ν hν => ?_⟩
  have h1 := HU d hd ν (by omega)
  have h2 := HL d hd ν (by omega)
  have h3 : ∑ e : Pairings d ν, c / C * ∑ S, ∑ T, wt (lam d) (pr e) S T ≤
      ∑ e : Pairings d ν, ∑ S, ∑ T,
        if T.card + (2 * ν) ^ 3 ≤ S.card then wt (lam d) (pr e) S T else 0 := by
    rw [← Finset.mul_sum]
    refine le_trans ?_ h2
    calc c / C * ∑ e : Pairings d ν, ∑ S, ∑ T, wt (lam d) (pr e) S T
        ≤ c / C * (C * ((2 * hh d ν)! * (ν * Lam d ^ mm d ν))) := by gcongr
      _ = c * ((2 * hh d ν)! * (ν * Lam d ^ mm d ν)) := by field_simp
  obtain ⟨e, -, he⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h3
  exact ⟨pr e, pr_invol e, he⟩

/-- The reduction of the lane's target to the two averages. -/
theorem slow_of_avg (hU : UpperAvg) (hL : LowerAvg) : HardCoreSlow :=
  slow_of_base (baseGood_of_avg hU hL)

section Fixed

variable {m D h : ℕ}

lemma compat_iff (om : Equiv.Perm (Fin m × Fin D)) (S T : Finset (Fin m)) :
    Compat om S T ↔ Disjoint ((S ×ˢ (univ : Finset (Fin D))).map om.toEmbedding)
      (T ×ˢ (univ : Finset (Fin D))) := by
  rw [Finset.disjoint_left]
  constructor
  · intro H x hx hT
    obtain ⟨⟨i, b⟩, hi, rfl⟩ := Finset.mem_map.mp hx
    exact H i (Finset.mem_product.mp hi).1 b (Finset.mem_product.mp hT).1
  · intro H i hi b hb
    exact H (Finset.mem_map.mpr ⟨(i, b), Finset.mem_product.mpr ⟨hi, mem_univ _⟩, rfl⟩)
      (Finset.mem_product.mpr ⟨hb, mem_univ _⟩)

/-- **The average over pairings for fixed label sets.** -/
theorem avg_fixed (hm : m * D = 2 * h) (a : ℝ) (S T : Finset (Fin m)) (hS : S.card * D ≤ h) :
    ∑ e : Fin h × Bool ≃ Fin m × Fin D, wt a (pr e) S T =
      a ^ (S.card + T.card) * ∑ j ∈ range (S.card * D / 2 + 1),
        (cntN h j (S.card * D - 2 * j) : ℝ) *
          ((((S \ T).card * D).choose (2 * j) : ℝ) *
            (((S ∪ T)ᶜ.card * D).choose (S.card * D - 2 * j) : ℝ)) := by
  have hβ : Fintype.card (Fin m × Fin D) = 2 * h := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
  have e0 : (S ×ˢ (univ : Finset (Fin D))).card = S.card * D := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have e1 : ((S ×ˢ (univ : Finset (Fin D))) \ (T ×ˢ (univ : Finset (Fin D)))).card
      = (S \ T).card * D := by
    have : (S ×ˢ (univ : Finset (Fin D))) \ (T ×ˢ (univ : Finset (Fin D)))
        = (S \ T) ×ˢ (univ : Finset (Fin D)) := by
      ext x; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have e2 : (((S ×ˢ (univ : Finset (Fin D))) ∪ (T ×ˢ (univ : Finset (Fin D))))ᶜ).card
      = (S ∪ T)ᶜ.card * D := by
    have : ((S ×ˢ (univ : Finset (Fin D))) ∪ (T ×ˢ (univ : Finset (Fin D))))ᶜ
        = (S ∪ T)ᶜ ×ˢ (univ : Finset (Fin D)) := by
      ext x; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have key := card_separated hβ (S ×ˢ (univ : Finset (Fin D))) (T ×ˢ (univ : Finset (Fin D)))
    (by rw [e0]; exact hS)
  rw [e0, e1, e2] at key
  have h1 : ∑ e : Fin h × Bool ≃ Fin m × Fin D, wt a (pr e) S T
      = a ^ (S.card + T.card) *
        (((univ : Finset (Fin h × Bool ≃ Fin m × Fin D)).filter fun e =>
          Disjoint ((S ×ˢ (univ : Finset (Fin D))).map (pr e).toEmbedding)
            (T ×ˢ (univ : Finset (Fin D)))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold wt
    rw [if_congr (compat_iff (pr e) S T) rfl rfl]
    split_ifs <;> simp
  rw [h1, key]
  push_cast; rfl

end Fixed

end CriticalMixing.HCLower
