import CriticalMixing.HardCore.Upper.High.Mass
import CriticalMixing.Shared.Moment
import CriticalMixing.Shared.InducedMoment

/-!
# One marked vertex per path

* `qual`: the qualifying full observations, at a center (any value) or at an occupied vertex of `U`.
* `mark G j₀ m x l Y z`: `z` is the element of `qual` chosen for the path `x :: l`. Any choice function works.
* `score`: the mass of the induced static paths on which `z` is marked.
* `exists_touch`: the induced paths with a center at `z`, or with `z` in `U`, have mass at most `C / j₀`. This is (9.4)
  with the bound for the centers. It bounds each score, by the moment bounds over paths and induced paths.
* `sum_score_red_le`: a red mark kills the path in the first query tree, so the red score is at most the
  probability that the walk dies.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Shared (IsInduced simplePaths)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {A : Finset V} {x : V} {j₀ m : ℕ}

/-- The centers `x_j`, `j₀ ≤ j < m`. -/
def cen (j₀ m : ℕ) (x : V) (l : List V) : Finset V := (Ico j₀ m).image fun j => en x (l.take j)

/-- The qualifying observations on a path. -/
def qual (G : SimpleGraph V) (j₀ m : ℕ) (x : V) (l : List V) (Y : Rec V) : Finset V :=
  (cen j₀ m x l ∩ Y.S) ∪ (nbr G j₀ m x l ∩ Y.O)

/-- The marked observation. -/
def mark (G : SimpleGraph V) (j₀ m : ℕ) (x : V) (l : List V) (Y : Rec V) (z : V) : Prop :=
  ∃ h : (qual G j₀ m x l Y).Nonempty, h.choose = z

theorem mark_mem {l : List V} {Y : Rec V} {z : V} (h : mark G j₀ m x l Y z) : z ∈ qual G j₀ m x l Y := by
  obtain ⟨h, rfl⟩ := h
  exact h.choose_spec

theorem mark_unique {l : List V} {Y : Rec V} {z z' : V} (h : mark G j₀ m x l Y z)
    (h' : mark G j₀ m x l Y z') : z = z' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- The score of a site: the mass of the induced static paths on which it is marked. -/
def score (G : SimpleGraph V) (d j₀ m : ℕ) (Q : St V) (Y : Rec V) (z : V) : ℝ :=
  av d m fun l => if IL G (fun _ => 1) Q.1 Q.2 l ∧ mark G j₀ m Q.2 l Y z then 1 else 0

theorem score_nonneg (Q : St V) (Y : Rec V) (z : V) : 0 ≤ score G d j₀ m Q Y z :=
  av_nonneg fun l _ => by split_ifs <;> norm_num

/-! ## The size of one score -/

/-- The paths of length `j` that end at `z`. -/
theorem av_end_le (z : V) (j : ℕ) :
    av d j (fun l => if SL G ℓ A x l then (if en x l = z then (1 : ℝ) else 0) else 0) ≤
      ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [← ite_and]
  rw [Finset.sum_boole]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun l => x :: l) (fun l hl => ?_)
    fun a _ b _ h => List.tail_eq_of_cons_eq h)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
  have := mem_simplePaths_of_SL h2 h3
  rwa [mem_Ls.1 h1] at this

/-- The induced paths of length `j + 1` that end at `z`, counted by their first `j` steps. -/
theorem av_ind_end_le (z : V) (j : ℕ) :
    av d j (fun l => if IL G ℓ A x (l ++ [z]) then (1 : ℝ) else 0) ≤
      (((simplePaths G x z (j + 1)).filter (IsInduced G)).card : ℝ) / (d : ℝ) ^ j := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_boole]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun l => x :: (l ++ [z])) (fun l hl => ?_)
    fun a _ b _ h => List.append_left_injective _ (List.tail_eq_of_cons_eq h))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
  have := mem_simplePaths_of_SL h2.1 (en_snoc x z l)
  rw [List.length_append, List.length_singleton, mem_Ls.1 h1] at this
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨this, h2.2⟩)

/-- The mass of the paths with a center at `z`. -/
theorem av_cen_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj₀ : 1 ≤ j₀) (z : V) :
    av d m (fun l => if IL G ℓ A x l ∧ z ∈ cen j₀ m x l then (1 : ℝ) else 0) ≤ 28 / j₀ := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  calc _ ≤ av d m (fun l => ∑ j ∈ Ico j₀ m,
        if IL G ℓ A x l then (if en x (l.take j) = z then (1 : ℝ) else 0) else 0) := by
        refine av_mono fun l _ => ?_
        have hnn : ∀ j ∈ Ico j₀ m, (0 : ℝ) ≤
            if IL G ℓ A x l then (if en x (l.take j) = z then (1 : ℝ) else 0) else 0 :=
          fun j _ => by split_ifs <;> norm_num
        by_cases h : IL G ℓ A x l ∧ z ∈ cen j₀ m x l
        swap
        · rw [ite_eq_right h]; exact Finset.sum_nonneg hnn
        · obtain ⟨j, hj, hz⟩ := Finset.mem_image.1 h.2
          rw [ite_eq_left h]
          refine le_trans ?_ (Finset.single_le_sum hnn hj)
          rw [ite_eq_left h.1, ite_eq_left hz]
    _ = ∑ j ∈ Ico j₀ m, av d m (fun l =>
        if IL G ℓ A x l then (if en x (l.take j) = z then (1 : ℝ) else 0) else 0) := av_sum _ _ _ _
    _ ≤ ∑ j ∈ Ico j₀ m, ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
        refine (av_take_le hd1 hG _ (fun _ h => h.1) IL_of_snoc h2.le (Or.inl (hj₀.trans h1))
          (fun l => if en x l = z then (1 : ℝ) else 0) fun l => by split_ifs <;> norm_num).trans
          (le_trans (av_mono fun l _ => ?_) (av_end_le (ℓ := ℓ) (A := A) z j))
        split_ifs with h3 h4 h5 h5 h5 <;> first | exact le_rfl | exact zero_le_one | exact absurd h3.1 h5
    _ ≤ ∑ j ∈ Icc j₀ m, ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ => by positivity
    _ ≤ 28 / j₀ := Shared.pathTail hd hG x z hj₀ m

/-- The first adjacency of a vertex of `U` gives an induced path to it. -/
theorem exists_first {l : List V} {z : V} (hl : IL G ℓ A x l) (hm : l.length = m)
    (hz : z ∈ nbr G j₀ m x l) :
    ∃ j ∈ Ico j₀ m, IL G (fun _ => 1) ∅ x (l.take j ++ [z]) := by
  obtain ⟨hzp, hex, hlt⟩ := mem_nbr.1 hz
  have hex' : ∃ j, j < m ∧ G.Adj (en x (l.take j)) z := by
    obtain ⟨j, hj, h⟩ := hex
    exact ⟨j, (Finset.mem_Ico.1 hj).2, h⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex'
  have h3 : ∀ i < Nat.find hex', ¬G.Adj (en x (l.take i)) z := fun i hi hadj =>
    Nat.find_min hex' hi ⟨hi.trans h1, hadj⟩
  set j := Nat.find hex' with hj
  have hj0 : j₀ ≤ j := by
    by_contra hcon
    exact hlt j (not_le.1 hcon) h2
  have hs : SL G (fun _ => 1) ∅ x (l.take j) :=
    SL_one (SL_mono (SL_take hl.1 j) (Finset.empty_subset A))
  refine ⟨j, Finset.mem_Ico.2 ⟨hj0, h1⟩, IL_snoc.2 ⟨⟨hs, (IL_take hl j).2⟩, SL_snoc.2
    ⟨hs, h2, fun h => hzp ?_, by simp, one_ne_zero⟩, fun v hv => ?_⟩⟩
  · rw [List.mem_cons] at h ⊢
    exact h.imp_right List.mem_of_mem_take
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hk' : k < j := by
      rw [List.length_dropLast, List.length_cons, List.length_take] at hk
      omega
    rw [List.getElem_dropLast, ← en_take (by rw [List.length_take]; omega), List.take_take,
      min_eq_left hk'.le]
    exact h3 k hk'

/-- The tail of the weights of induced paths between two vertices. -/
theorem exists_indTail : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 2 ≤ d →
    (∀ v, G.degree v ≤ d + 1) → ∀ (x z : V) (i m : ℕ), 1 ≤ i →
      ∑ j ∈ Ico i m, (((simplePaths G x z (j + 1)).filter (IsInduced G)).card : ℝ) / (d : ℝ) ^ j ≤
        C / i := by
  obtain ⟨C, hC, h⟩ := Shared.inducedPathMoment
  refine ⟨C, hC, ?_⟩
  intro V _ G d hd hG x z i m hi
  have hd' : (0 : ℝ) < d := by positivity
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  set w : ℕ → ℝ := fun j => ((simplePaths G x z j).filter (IsInduced G)).card / (d : ℝ) ^ j with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by positivity
  have hmom : ∑ j ∈ range (Fintype.card V), (j : ℝ) * w j ≤ C / d := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h V G d hd hG x z)
    rw [hw, mul_div_assoc]
  have hbig : ∀ j, Fintype.card V ≤ j → w j = 0 := fun j hj => by
    simp only [hw, Shared.simplePaths_eq_empty hj, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_div]
  have h1 : ∑ j ∈ Ico i m, ((j + 1 : ℕ) : ℝ) * w (j + 1) ≤ C / d := by
    refine le_trans ?_ hmom
    rw [← Finset.sum_image (s := Ico i m) (g := fun j => j + 1) (f := fun j : ℕ => (j : ℝ) * w j)
      (fun a _ b _ h => by simpa using h)]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j < Fintype.card V),
      Finset.sum_eq_zero (s := ((Ico i m).image fun j => j + 1).filter fun j => ¬j < Fintype.card V)
        fun j hj => by rw [hbig j (not_lt.1 (Finset.mem_filter.1 hj).2), mul_zero], add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg j) (hw0 j)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  rw [le_div_iff₀ hi', Finset.sum_mul]
  calc _ ≤ ∑ j ∈ Ico i m, d * (((j + 1 : ℕ) : ℝ) * w (j + 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h2 : (i : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.1 hj).1.trans (Nat.le_succ j)
        have h3 : (((simplePaths G x z (j + 1)).filter (IsInduced G)).card : ℝ) / (d : ℝ) ^ j =
            d * w (j + 1) := by
          simp only [hw, pow_succ]
          field_simp
        rw [h3, mul_comm _ (i : ℝ), ← mul_assoc, mul_comm (i : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hw0 _)) hd'.le
    _ ≤ d * (C / d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 hd'.le
    _ = C := mul_div_cancel₀ _ hd'.ne'

/-- The mass of the paths with `z` in `U`. -/
theorem av_nbr_le {C : ℝ} (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj₀ : 1 ≤ j₀) (z : V)
    (hC : ∑ j ∈ Ico j₀ m, (((simplePaths G x z (j + 1)).filter (IsInduced G)).card : ℝ) /
      (d : ℝ) ^ j ≤ C / j₀) :
    av d m (fun l => if IL G ℓ A x l ∧ z ∈ nbr G j₀ m x l then (1 : ℝ) else 0) ≤ C / j₀ := by
  refine le_trans ?_ hC
  calc _ ≤ av d m (fun l => ∑ j ∈ Ico j₀ m, if IL G ℓ A x l then
        (if IL G (fun _ => 1) ∅ x (l.take j ++ [z]) then (1 : ℝ) else 0) else 0) := by
        refine av_mono fun l hl => ?_
        have hnn : ∀ j ∈ Ico j₀ m, (0 : ℝ) ≤ if IL G ℓ A x l then
            (if IL G (fun _ => 1) ∅ x (l.take j ++ [z]) then (1 : ℝ) else 0) else 0 :=
          fun j _ => by split_ifs <;> norm_num
        by_cases h : IL G ℓ A x l ∧ z ∈ nbr G j₀ m x l
        swap
        · rw [ite_eq_right h]; exact Finset.sum_nonneg hnn
        · obtain ⟨j, hj, hz⟩ := exists_first h.1 hl h.2
          rw [ite_eq_left h]
          refine le_trans ?_ (Finset.single_le_sum hnn hj)
          rw [ite_eq_left h.1, ite_eq_left hz]
    _ = ∑ j ∈ Ico j₀ m, av d m (fun l => if IL G ℓ A x l then
        (if IL G (fun _ => 1) ∅ x (l.take j ++ [z]) then (1 : ℝ) else 0) else 0) := av_sum _ _ _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
        refine (av_take_le hd hG _ (fun _ h => h.1) IL_of_snoc h2.le (Or.inl (hj₀.trans h1))
          (fun l => if IL G (fun _ => 1) ∅ x (l ++ [z]) then (1 : ℝ) else 0)
          fun l => by split_ifs <;> norm_num).trans
          (le_trans (av_mono fun l _ => ?_) (av_ind_end_le (ℓ := fun _ => 1) (A := ∅) z j))
        split_ifs <;> norm_num

/-- The constant in the bounds for the mass of the paths through, or next to, a vertex. -/
theorem exists_touch : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d : ℕ), 2 ≤ d → (∀ v, G.degree v ≤ d + 1) → ∀ (ℓ : V → ℝ) (A : Finset V) (x z : V) (j₀ m : ℕ),
      1 ≤ j₀ → av d m (fun l => if IL G ℓ A x l ∧ (z ∈ cen j₀ m x l ∨ z ∈ nbr G j₀ m x l)
        then (1 : ℝ) else 0) ≤ C / j₀ := by
  obtain ⟨C, hC, h⟩ := exists_indTail
  refine ⟨28 + C, by positivity, ?_⟩
  intro V _ _ G d hd hG ℓ A x z j₀ m hj₀
  have h1 := av_cen_le (ℓ := ℓ) (A := A) (x := x) (m := m) hd hG hj₀ z
  have h2 := av_nbr_le (ℓ := ℓ) (A := A) (le_trans (by norm_num) hd) hG hj₀ z (h V G d hd hG x z j₀ m hj₀)
  rw [add_div]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← av_add]
  refine av_mono fun l _ => ?_
  by_cases h3 : IL G ℓ A x l <;> by_cases h4 : z ∈ cen j₀ m x l <;>
    by_cases h5 : z ∈ nbr G j₀ m x l <;> simp [h3, h4, h5]

theorem qual_sub {l : List V} {Y : Rec V} {z : V} (h : z ∈ qual G j₀ m x l Y) :
    z ∈ cen j₀ m x l ∨ z ∈ nbr G j₀ m x l :=
  (Finset.mem_union.1 h).imp (fun h => (Finset.mem_inter.1 h).1) fun h => (Finset.mem_inter.1 h).1

/-! ## The red score -/

theorem act_eq_zero_of_mem {lam : V → ℝ} {r : ℝ} {Y : Rec V} {v : V} (h : v ∈ Y.S) :
    act G lam r Y v = 0 := ite_eq_left (Or.inl h)

theorem act_eq_zero_of_adj {lam : V → ℝ} {r : ℝ} {Y : Rec V} {u v : V} (hu : u ∈ Y.O)
    (h : G.Adj u v) : act G lam r Y v = 0 :=
  ite_eq_left (Or.inr (Or.inr ⟨u, Finset.mem_union_left _ hu, h⟩))

/-- A path with a qualifying red site is dead in the first query tree. -/
theorem not_SL_of_red {lam : V → ℝ} {r : ℝ} {X : V → Bool} {S W E : Finset V} {l : List V} {z : V}
    (hj₀ : 1 ≤ j₀) (hm : l.length = m) (hz : z ∈ qual G j₀ m x l (obs X W E)) (hzS : z ∈ S) :
    ¬SL G (act G lam r (obs X S E)) A x l := by
  intro h
  have key : ∀ j ∈ Ico j₀ m, act G lam r (obs X S E) (en x (l.take j)) ≠ 0 := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
    exact (h.2.2 _ (en_take_mem_tail (hj₀.trans h1) (by omega))).2
  rcases Finset.mem_union.1 hz with h1 | h1
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h1).1
    exact key j hj (act_eq_zero_of_mem hzS)
  · obtain ⟨h2, h3⟩ := Finset.mem_inter.1 h1
    obtain ⟨-, ⟨j, hj, hadj⟩, -⟩ := mem_nbr.1 h2
    have hzO : z ∈ (obs X S E).O := Finset.mem_filter.2 ⟨hzS, (Finset.mem_filter.1 h3).2⟩
    exact key j hj (act_eq_zero_of_adj hzO hadj.symm)

/-- The red score is at most the probability that the walk dies in the first query tree. -/
theorem sum_score_red_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj₀ : 1 ≤ j₀) {lam : V → ℝ}
    {r : ℝ} {X : V → Bool} {S W E : Finset V} {Q : St V} (hQ : Nontop G Q) :
    ∑ z ∈ S, score G d j₀ m Q (obs X W E) z ≤
      1 - (uw G d unifOrd (act G lam r (obs X S E)))^[m] (fun _ => 1) Q := by
  set ℓ := act G lam r (obs X S E) with hℓ
  have h1 := av_SL_le_one (ℓ := fun _ => 1) hd hG m hQ
  have h2 : (uw G d unifOrd ℓ)^[m] (fun _ => 1) Q ≤
      av d m fun l => if SL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0 := by
    refine (uw_le_av_SL (g := fun _ => 1) (fun _ => zero_le_one) m Q).trans (av_mono fun l _ => ?_)
    split_ifs
    · rw [mul_one]; exact kap_le_one _
    · exact le_rfl
  have h3 : ∑ z ∈ S, score G d j₀ m Q (obs X W E) z ≤
      av d m (fun l => (if SL G (fun _ => 1) Q.1 Q.2 l then (1 : ℝ) else 0) -
        if SL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0) := by
    simp only [score]
    rw [← av_sum]
    refine av_mono fun l hl => ?_
    by_cases hex : ∃ z ∈ S, IL G (fun _ => 1) Q.1 Q.2 l ∧ mark G j₀ m Q.2 l (obs X W E) z
    · obtain ⟨z, hz, hI, hmk⟩ := hex
      rw [Finset.sum_eq_single_of_mem z hz fun z' _ hne => ite_eq_right fun h => hne (mark_unique h.2 hmk),
        ite_eq_left ⟨hI, hmk⟩, ite_eq_left hI.1, ite_eq_right (not_SL_of_red hj₀ hl (mark_mem hmk) hz), sub_zero]
    · push Not at hex
      rw [Finset.sum_eq_zero fun z hz => ite_eq_right fun h => hex z hz h.1 h.2]
      split_ifs with h4 h5 h5
      · norm_num
      · norm_num
      · exact absurd (SL_one h5) h4
      · norm_num
  rw [av_sub] at h3
  linarith

end CriticalMixing.HardCoreUpper.High
