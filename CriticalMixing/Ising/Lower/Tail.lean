import CriticalMixing.Ising.Lower.Lift
import Mathlib.Tactic.FieldSimp

/-!
# Even subgraphs rarely fill a matching

For a fixed lift, the even edge sets that use almost all of the `N` edges between some two fibres have total weight
at most a quarter of the partition function. Replacing the edge weight `t` by `4` on the `N` edges between two fibres
multiplies the spin sum by at most `5 ^ N` compared with deleting them.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

section Even

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- All degrees are even. -/
def Evn (F : Finset (Sym2 W)) : Prop := ∀ z, Even (deg F z)

instance (F : Finset (Sym2 W)) : Decidable (Evn F) := Fintype.decidableForallFintype

lemma par_self {F : Finset (Sym2 W)} (u : W) : Par F u u ↔ Evn F := by
  refine forall_congr' fun z => ?_
  by_cases h : z = u <;> simp [h, Nat.even_add_one]

/-- The sum over even edge sets in `E`. -/
def zsum (E : Finset (Sym2 W)) (τ : Sym2 W → ℝ) : ℝ :=
  ∑ D ∈ E.powerset, if Evn D then ∏ e ∈ D, τ e else 0

lemma spin_sum_eq [Nonempty W] {E : Finset (Sym2 W)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (τ : Sym2 W → ℝ) :
    ∑ σ : W → Bool, ∏ e ∈ E, (1 + τ e * es σ e) = 2 ^ Fintype.card W * zsum E τ := by
  obtain ⟨u⟩ := ‹Nonempty W›
  have h := expansion (Function.Embedding.refl W) E hE τ u u
  simp only [Function.Embedding.refl_apply, spin_mul_self, one_mul, par_self] at h
  exact h

/-- Raising the weights on `C` from `0` to `4` costs at most `5 ^ |C|`. -/
lemma zsum_four_le [Nonempty W] {E C : Finset (Sym2 W)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (hC : C ⊆ E) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    zsum E (fun e => if e ∈ C then 4 else t) ≤ 5 ^ #C * zsum E fun _ => t := by
  have h1 : zsum E (fun e => if e ∈ C then 4 else t) ≤ 5 ^ #C * zsum E fun e => if e ∈ C then 0 else t := by
    have h2 : (0 : ℝ) < 2 ^ Fintype.card W := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    rw [mul_left_comm, ← spin_sum_eq hE, ← spin_sum_eq hE, mul_sum]
    refine sum_le_sum fun σ _ => ?_
    have h3 : (5 : ℝ) ^ #C = ∏ e ∈ E, if e ∈ C then 5 else 1 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, inter_eq_right.2 hC]
    rw [h3, ← prod_mul_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun e _ => ?_
    rcases es_eq_or σ e with h | h <;> rw [h] <;> split_ifs
    · norm_num
    · rw [abs_of_nonneg] <;> linarith
    · norm_num
    · rw [abs_of_nonneg] <;> linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine sum_le_sum fun D _ => ?_
  split_ifs
  · refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_ <;> split_ifs <;> linarith
  · exact le_rfl

end Even

variable {s N : ℕ}

/-- `D` leaves enough room in the matching between the two fibres `c`. -/
def Good (D : Finset (Sym2 (Fin s × Fin N))) (c : Sym2 (Fin s)) : Prop := N ≤ 10 * (N + 1 - #(cls D c))

instance (D : Finset (Sym2 (Fin s × Fin N))) (c : Sym2 (Fin s)) : Decidable (Good D c) :=
  inferInstanceAs (Decidable (_ ≤ _))

variable [base : LiftBase]

lemma card_cls_edges_le (ρ : Lift s N) {x y : Fin s} (hxy : x ≠ y) :
    #(cls (liftGraph ρ).edgeFinset s(x, y)) ≤ N := by
  have : cls (liftGraph ρ).edgeFinset s(x, y) ⊆ univ.image fun i => s((x, i), (y, ρ.1 x y i)) := by
    intro e he
    induction e with
    | _ p q =>
      obtain ⟨a, i⟩ := p
      obtain ⟨b, j⟩ := q
      simp only [cls, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, liftGraph_adj,
        Sym2.map_mk, Sym2.eq_iff] at he
      obtain ⟨⟨-, h⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
      · exact mem_image.2 ⟨i, mem_univ _, by rw [h]⟩
      · refine mem_image.2 ⟨j, mem_univ _, ?_⟩
        rw [Sym2.eq_swap, ρ.2 a b, ← h]
        simp
  refine (card_le_card this).trans (card_image_le.trans ?_)
  simp

/-- The arithmetic behind the tail bound. -/
lemma tail_arith {T N : ℕ} (hTN : T ≤ N) (h : 10 * (N + 1 - T) < N) : 64 * 5 ^ N ≤ 8 ^ T := by
  have h1 : 9 * N + 11 ≤ T * 10 := by omega
  have h2 : 11 ≤ N := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  refine (Nat.pow_le_pow_iff_left (n := 10) (by norm_num)).1 ?_
  calc (64 * 5 ^ (11 + k)) ^ 10 = (64 ^ 10 * 5 ^ 110) * (5 ^ 10) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
        congr 2
        ring
    _ ≤ 8 ^ 110 * (8 ^ 9) ^ k := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) k)
    _ = 8 ^ (9 * (11 + k) + 11) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 8 ^ (T * 10) := Nat.pow_le_pow_right (by norm_num) h1
    _ = (8 ^ T) ^ 10 := by rw [pow_mul]

/-- The partition function of a lift. -/
def Zr (t : ℝ) (ρ : Lift s N) : ℝ := ∑ D ∈ (liftGraph ρ).edgeFinset.powerset, if Evn D then t ^ #D else 0

lemma Zr_eq (t : ℝ) (ρ : Lift s N) : Zr t ρ = zsum (liftGraph ρ).edgeFinset fun _ => t := by
  simp [Zr, zsum]

lemma Zr_pos {t : ℝ} (ht : 0 ≤ t) (ρ : Lift s N) : 0 < Zr t ρ := by
  have h : (if Evn (∅ : Finset (Sym2 (Fin s × Fin N))) then t ^ #(∅ : Finset (Sym2 (Fin s × Fin N))) else 0) ≤
      Zr t ρ := by
    refine single_le_sum (f := fun D => if Evn D then t ^ #D else 0) (fun D _ => ?_) (empty_mem_powerset _)
    split_ifs <;> positivity
  refine lt_of_lt_of_le ?_ h
  rw [ite_eq_left (show Evn _ from fun z => by simp [deg_empty])]
  simp

/-- Even sets that nearly fill the matching between two given fibres have small weight. -/
lemma bad_one [Nonempty (Fin s × Fin N)] {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (ρ : Lift s N)
    {x y : Fin s} (hxy : x ≠ y) :
    ∑ D ∈ (liftGraph ρ).edgeFinset.powerset, (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0)
      ≤ t ^ 2 / 16 * Zr t ρ := by
  set E := (liftGraph ρ).edgeFinset with hE
  set C := cls E s(x, y) with hC
  have hCN : #C ≤ N := card_cls_edges_le ρ hxy
  have hCE : C ⊆ E := filter_subset _ _
  have h1 := zsum_four_le (not_isDiag_of_subset (liftGraph ρ) (Subset.refl E)) hCE ht (by linarith)
  rw [← Zr_eq] at h1
  have hZ := (Zr_pos ht ρ).le
  have h2 : zsum E (fun e => if e ∈ C then 4 else t) ≤ 5 ^ N * Zr t ρ :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hCN) hZ)
  have h3 : ∑ D ∈ E.powerset, (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0)
      ≤ t ^ 2 / 16 / 5 ^ N * zsum E (fun e => if e ∈ C then 4 else t) := by
    unfold zsum
    rw [mul_sum]
    refine sum_le_sum fun D hD => ?_
    have hD' := mem_powerset.1 hD
    by_cases he : Evn D
    swap
    · simp [he]
    rw [ite_eq_left he]
    have hprod : ∏ e ∈ D, (if e ∈ C then (4 : ℝ) else t) = 4 ^ #(cls D s(x, y)) * t ^ (#D - #(cls D s(x, y))) := by
      rw [prod_ite, prod_const, prod_const]
      have h4 : ({e ∈ D | e ∈ C} : Finset _) = cls D s(x, y) := by
        ext e
        simp only [hC, cls, mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hD' h.1, h.2⟩⟩
      have h5 := card_filter_add_card_filter_not (s := D) (fun e => e ∈ C)
      rw [h4] at h5 ⊢
      congr 2
      omega
    by_cases hg : Good D s(x, y)
    · simp only [hg, not_true, and_false, ite_false]
      refine mul_nonneg (by positivity) (prod_nonneg fun e _ => ?_)
      split_ifs <;> linarith
    rw [ite_eq_left ⟨he, hg⟩, hprod]
    have hTD : #(cls D s(x, y)) ≤ #D := card_filter_le _ _
    have hTN : #(cls D s(x, y)) ≤ N :=
      (card_le_card (filter_subset_filter _ hD')).trans hCN
    unfold Good at hg
    push Not at hg
    generalize #(cls D s(x, y)) = T at *
    have h6 := tail_arith hTN hg
    have h7 : 2 ≤ T := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hTD
    obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le h7
    rw [hr, show 2 + T' + r - (2 + T') = r by omega]
    have h8 : (64 : ℝ) * 5 ^ N ≤ 8 ^ (2 + T') := by exact_mod_cast h6
    have h9 : t ^ T' * 2 ^ T' ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by linarith) (by linarith)
    have h10 : (0 : ℝ) < 5 ^ N := by positivity
    have h11 : t ^ T' ≤ 4 ^ (2 + T') / 16 / 5 ^ N := by
      rw [le_div_iff₀ h10, le_div_iff₀ (by norm_num)]
      have h12 : (8 : ℝ) ^ (2 + T') = 64 * (2 ^ T' * 4 ^ T') := by
        rw [pow_add, ← mul_pow]; norm_num
      have h13 : (5 : ℝ) ^ N ≤ 2 ^ T' * 4 ^ T' := by linarith
      calc t ^ T' * 5 ^ N * 16 ≤ t ^ T' * (2 ^ T' * 4 ^ T') * 16 := by gcongr
        _ = (t ^ T' * 2 ^ T') * (4 ^ T' * 16) := by ring
        _ ≤ 1 * (4 ^ T' * 16) := by gcongr
        _ = 4 ^ (2 + T') := by rw [pow_add]; ring
    calc t ^ (2 + T' + r) = t ^ 2 * t ^ r * t ^ T' := by ring
      _ ≤ t ^ 2 * t ^ r * (4 ^ (2 + T') / 16 / 5 ^ N) := by gcongr
      _ = t ^ 2 / 16 / 5 ^ N * (4 ^ (2 + T') * t ^ r) := by ring
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- **Tail bound**: bad even sets carry at most a quarter of the weight. -/
theorem bad_le [Nonempty (Fin s × Fin N)] {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hst : s * t ≤ 3)
    (ρ : Lift s N) :
    ∑ D ∈ (liftGraph ρ).edgeFinset.powerset,
        (if Evn D ∧ ¬ (∀ x y, x ≠ y → Good D s(x, y)) then t ^ #D else 0) ≤ 9 * Zr t ρ / 16 := by
  have hZ := (Zr_pos ht ρ).le
  calc _ ≤ ∑ D ∈ (liftGraph ρ).edgeFinset.powerset, ∑ x, ∑ y,
          (if x ≠ y then (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) := by
        refine sum_le_sum fun D _ => ?_
        have hnn : ∀ x y : Fin s, 0 ≤
            (if x ≠ y then (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) := by
          intro x y; split_ifs <;> positivity
        split_ifs with h
        · obtain ⟨he, h⟩ := h
          push Not at h
          obtain ⟨x, y, hxy, hg⟩ := h
          calc t ^ #D = (if x ≠ y then (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) := by
                rw [ite_eq_left hxy, ite_eq_left ⟨he, hg⟩]
            _ ≤ ∑ y, (if x ≠ y then (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) :=
                single_le_sum (f := fun y => if x ≠ y then
                  (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) (fun y _ => hnn x y) (mem_univ y)
            _ ≤ _ := single_le_sum (f := fun x => ∑ y, if x ≠ y then
                  (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0)
                  (fun x _ => sum_nonneg fun y _ => hnn x y) (mem_univ x)
        · exact sum_nonneg fun x _ => sum_nonneg fun y _ => hnn x y
    _ = ∑ x, ∑ y, ∑ D ∈ (liftGraph ρ).edgeFinset.powerset,
          (if x ≠ y then (if Evn D ∧ ¬ Good D s(x, y) then t ^ #D else 0) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ _x : Fin s, ∑ _y : Fin s, t ^ 2 / 16 * Zr t ρ := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hxy : x = y
        · simp [hxy]; positivity
        · simpa only [ne_eq, hxy, not_false_iff, ite_true] using bad_one ht ht1 ρ hxy
    _ = (s * t) ^ 2 / 16 * Zr t ρ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 3 ^ 2 / 16 * Zr t ρ := by gcongr
    _ = 9 * Zr t ρ / 16 := by ring

end CriticalMixing.IsingLower
