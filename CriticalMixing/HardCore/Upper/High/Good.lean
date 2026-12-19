import CriticalMixing.HardCore.Upper.High.Paths

/-!
# Counting the missing slots, and the distinct neighbours of a path

The vertex at position `i` of the path `x :: l` is `en x (l.take i)`.

* `ex G ℓ A x low l`: the number of vertices that extend the live induced path `l` and are not low.
* `av_good_ge`: if the induced paths have mass at least `1 - η₁` at every length, and those with a low end have mass
  at most `η₂`, then up to mass `η₁ + (η₁ + η₂) / ε` a path misses at most `ε d m` slots. This is where the
  paper's counts `D_j` and `L_j'` enter: the missing slots have average `d (I_j - I_{j+1} + B_{j+1})`.
* `nbr G j₀ m x l`: the set `U` of (9.1), the vertices off the path adjacent to a center `x_j`, `j₀ ≤ j < m`, and to no
  earlier vertex.
* `card_nbr_ge`: the slots that are not missed give distinct elements of `U`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Shared (IsInduced)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {A : Finset V} {x : V}

/-! ## Positions -/

theorem en_take {l : List V} : ∀ {i : ℕ} (hi : i ≤ l.length),
    en x (l.take i) = (x :: l)[i]'(by simp only [List.length_cons]; omega) := by
  induction l generalizing x with
  | nil => intro i hi; obtain rfl : i = 0 := by simpa using hi
           rfl
  | cons u l ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons, en_cons, ih (by simpa using hi)]
      rfl

theorem en_take_mem (l : List V) (i : ℕ) : en x (l.take i) ∈ x :: l := by
  have h := en_mem x (l.take i)
  rw [List.mem_cons] at h ⊢
  exact h.imp_right List.mem_of_mem_take

theorem en_take_mem_tail {l : List V} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    en x (l.take i) ∈ l := by
  rw [en_take h2]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [List.getElem_cons_succ]
  exact List.getElem_mem _

theorem exists_pos {l : List V} {z : V} (h : z ∈ x :: l) : ∃ i ≤ l.length, en x (l.take i) = z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hi' : i ≤ l.length := by simp only [List.length_cons] at hi; omega
  exact ⟨i, hi', en_take hi'⟩

theorem pos_inj {l : List V} (h : (x :: l).Nodup) {i k : ℕ} (hi : i ≤ l.length) (hk : k ≤ l.length)
    (he : en x (l.take i) = en x (l.take k)) : i = k := by
  rw [en_take hi, en_take hk] at he
  exact (h.getElem_inj_iff).1 he

theorem pos_not_adj {l : List V} (h : IsInduced G (x :: l)) {i k : ℕ} (hik : i + 1 < k)
    (hk : k ≤ l.length) : ¬G.Adj (en x (l.take i)) (en x (l.take k)) := by
  rw [en_take (show i ≤ l.length by omega), en_take hk]
  exact h i k (by simp only [List.length_cons]; omega) hik

theorem pos_snoc {l : List V} {u : V} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ l.length) :
    en x ((l.take j ++ [u]).take i) = en x (l.take i) := by
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    min_eq_left hij]

/-- An extension of an induced prefix is adjacent to its end only. -/
theorem ext_not_adj {l : List V} {u : V} {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (h : IL G ℓ A x (l.take j ++ [u])) : ¬G.Adj (en x (l.take i)) u := by
  have hlen : (l.take j ++ [u]).length = j + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton]; omega
  have := pos_not_adj h.2 (i := i) (k := j + 1) (by omega) hlen.ge
  rwa [pos_snoc hij.le hj, List.take_of_length_le hlen.le, en_snoc] at this

/-! ## Missing slots -/

/-- The number of extensions of a live induced path by a vertex that is not low. -/
def ex (G : SimpleGraph V) (ℓ : V → ℝ) (A : Finset V) (x : V) (low : V → Prop) (l : List V) : ℕ :=
  (univ.filter fun u => IL G ℓ A x (l ++ [u]) ∧ ¬low u).card

theorem ex_eq_zero {low : V → Prop} {l : List V} (h : ¬IL G ℓ A x l) : ex G ℓ A x low l = 0 := by
  rw [ex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ hu => h (IL_of_snoc l u hu.1)

theorem ex_le (hG : ∀ v, G.degree v ≤ d + 1) (hQ : ∃ w ∈ A, G.Adj x w) (low : V → Prop) (l : List V) :
    ex G ℓ A x low l ≤ d := by
  by_cases h : IL G ℓ A x l
  · exact (Finset.card_le_card (Finset.monotone_filter_right _ fun u _ hu => hu.1.1)).trans
      (card_ext_le hG (Or.inr hQ) h.1)
  · rw [ex_eq_zero h]; exact Nat.zero_le d

/-- The average number of missing slots at one position. -/
theorem av_missing_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hQ : ∃ w ∈ A, G.Adj x w)
    (low : V → Prop) {j : ℕ} {η₁ η₂ : ℝ}
    (H1 : 1 - η₁ ≤ av d (j + 1) fun l => if IL G ℓ A x l then (1 : ℝ) else 0)
    (H2 : av d (j + 1) (fun l => if IL G ℓ A x l ∧ low (en x l) then (1 : ℝ) else 0) ≤ η₂) :
    av d j (fun l => if IL G ℓ A x l then (d : ℝ) - ex G ℓ A x low l else 0) ≤ d * (η₁ + η₂) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : av d (j + 1) (fun l => if IL G ℓ A x l then (1 : ℝ) else 0) =
      av d (j + 1) (fun l => if IL G ℓ A x l ∧ low (en x l) then (1 : ℝ) else 0) +
        av d (j + 1) (fun l => if IL G ℓ A x l ∧ ¬low (en x l) then (1 : ℝ) else 0) := by
    rw [← av_add]
    refine av_congr fun l _ => ?_
    by_cases h1 : IL G ℓ A x l <;> by_cases h2 : low (en x l) <;> simp [h1, h2]
  have e2 : av d (j + 1) (fun l => if IL G ℓ A x l ∧ ¬low (en x l) then (1 : ℝ) else 0) =
      (d : ℝ)⁻¹ * av d j fun l => (ex G ℓ A x low l : ℝ) := by
    rw [av_snoc, ← av_mul_left]
    refine av_congr fun l _ => ?_
    simp only [en_snoc]
    rw [Finset.sum_boole, ex, div_eq_inv_mul]
  have e3 : av d j (fun l => if IL G ℓ A x l then (d : ℝ) - ex G ℓ A x low l else 0) =
      d * av d j (fun l => if IL G ℓ A x l then (1 : ℝ) else 0) -
        av d j fun l => (ex G ℓ A x low l : ℝ) := by
    rw [← av_mul_left, ← av_sub]
    refine av_congr fun l _ => ?_
    split_ifs with h
    · rw [mul_one]
    · rw [ex_eq_zero h]; simp
  have e4 : av d j (fun l => if IL G ℓ A x l then (1 : ℝ) else 0) ≤ 1 :=
    (av_mono fun l _ => by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact zero_le_one
      · exact le_rfl).trans (av_SL_le_one (ℓ := ℓ) hd hG j hQ)
  have e5 : av d j (fun l => (ex G ℓ A x low l : ℝ)) =
      d * av d (j + 1) (fun l => if IL G ℓ A x l ∧ ¬low (en x l) then (1 : ℝ) else 0) := by
    rw [e2, mul_inv_cancel_left₀ hd'.ne']
  rw [e3, e5, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hd'.le
  linarith

/-- Up to a small mass, an induced live path misses at most `ε d m` slots. -/
theorem av_good_ge (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hQ : ∃ w ∈ A, G.Adj x w)
    (low : V → Prop) {m j₀ : ℕ} (hm : 1 ≤ m) {η₁ η₂ ε : ℝ} (hε : 0 < ε)
    (H1 : ∀ j ≤ m, 1 - η₁ ≤ av d j fun l => if IL G ℓ A x l then (1 : ℝ) else 0)
    (H2 : ∀ j < m, av d (j + 1) (fun l => if IL G ℓ A x l ∧ low (en x l) then (1 : ℝ) else 0) ≤ η₂) :
    1 - η₁ - (η₁ + η₂) / ε ≤ av d m fun l => if IL G ℓ A x l ∧
      ∑ j ∈ Ico j₀ m, ((d : ℝ) - ex G ℓ A x low (l.take j)) ≤ ε * d * m then (1 : ℝ) else 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnn : ∀ l, 0 ≤ (d : ℝ) - ex G ℓ A x low l := fun l =>
    sub_nonneg.2 (by exact_mod_cast ex_le hG hQ low l)
  set good : List V → Prop := fun l =>
    ∑ j ∈ Ico j₀ m, ((d : ℝ) - ex G ℓ A x low (l.take j)) ≤ ε * d * m with hgood
  have hstep : ∀ j < m, av d j (fun l => if IL G ℓ A x l then (d : ℝ) - ex G ℓ A x low l else 0) ≤
      d * (η₁ + η₂) := fun j hj => av_missing_le hd hG hQ low (H1 (j + 1) hj) (H2 j hj)
  have hη : 0 ≤ d * (η₁ + η₂) := le_trans (av_nonneg fun l _ => by
    split_ifs <;> [exact hnn l; exact le_rfl]) (hstep 0 hm)
  have hbad : ε * d * m * av d m (fun l => if IL G ℓ A x l ∧ ¬good l then (1 : ℝ) else 0) ≤
      m * (d * (η₁ + η₂)) := by
    rw [← av_mul_left]
    calc _ ≤ av d m (fun l => ∑ j ∈ Ico j₀ m,
          if IL G ℓ A x l then (d : ℝ) - ex G ℓ A x low (l.take j) else 0) := by
          refine av_mono fun l _ => ?_
          by_cases h1 : IL G ℓ A x l
          · simp only [h1, true_and, ite_true]
            split_ifs with h2
            · rw [mul_zero]; exact Finset.sum_nonneg fun j _ => hnn _
            · rw [mul_one]; exact (not_le.1 h2).le
          · simp [h1]
      _ = ∑ j ∈ Ico j₀ m, av d m (fun l =>
          if IL G ℓ A x l then (d : ℝ) - ex G ℓ A x low (l.take j) else 0) := av_sum _ _ _ _
      _ ≤ ∑ _j ∈ Ico j₀ m, d * (η₁ + η₂) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm := (Finset.mem_Ico.1 hj).2
          exact (av_take_le hd hG _ (fun _ h => h.1) IL_of_snoc hjm.le (Or.inr hQ)
            (fun l => (d : ℝ) - ex G ℓ A x low l) hnn).trans (hstep j hjm)
      _ ≤ m * (d * (η₁ + η₂)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j₀) hη
  have hbad' : av d m (fun l => if IL G ℓ A x l ∧ ¬good l then (1 : ℝ) else 0) ≤ (η₁ + η₂) / ε := by
    rw [le_div_iff₀ hε]
    refine le_of_mul_le_mul_left ?_ (mul_pos hm' hd')
    calc _ = ε * d * m * av d m (fun l => if IL G ℓ A x l ∧ ¬good l then (1 : ℝ) else 0) := by ring
      _ ≤ m * (d * (η₁ + η₂)) := hbad
      _ = _ := by ring
  have hsplit : av d m (fun l => if IL G ℓ A x l then (1 : ℝ) else 0) =
      av d m (fun l => if IL G ℓ A x l ∧ good l then (1 : ℝ) else 0) +
        av d m (fun l => if IL G ℓ A x l ∧ ¬good l then (1 : ℝ) else 0) := by
    rw [← av_add]
    refine av_congr fun l _ => ?_
    by_cases h1 : IL G ℓ A x l <;> by_cases h2 : good l <;> simp [h1, h2]
  have := H1 m le_rfl
  linarith

/-! ## Distinct neighbours -/

/-- The set `U` of (9.1): the vertices off the path that are adjacent to a center and to no vertex before the
centers. -/
def nbr (G : SimpleGraph V) (j₀ m : ℕ) (x : V) (l : List V) : Finset V :=
  univ.filter fun z => z ∉ x :: l ∧ (∃ j ∈ Ico j₀ m, G.Adj (en x (l.take j)) z) ∧
    ∀ i < j₀, ¬G.Adj (en x (l.take i)) z

theorem mem_nbr {j₀ m : ℕ} {l : List V} {z : V} : z ∈ nbr G j₀ m x l ↔
    z ∉ x :: l ∧ (∃ j ∈ Ico j₀ m, G.Adj (en x (l.take j)) z) ∧
      ∀ i < j₀, ¬G.Adj (en x (l.take i)) z := by simp [nbr]

/-- The slots that are not missed lead to distinct elements of `U`, apart from the next path vertices. -/
theorem card_nbr_ge (low : V → Prop) {l : List V} {m j₀ : ℕ} (hl : IL G ℓ A x l) (hm : l.length = m) :
    ∑ j ∈ Ico j₀ m, ((ex G ℓ A x low (l.take j) : ℝ) - 1) ≤
      ((nbr G j₀ m x l).filter fun z => ℓ z ≠ 0 ∧ ¬low z).card := by
  set E : ℕ → Finset V := fun j =>
    (univ.filter fun u => IL G ℓ A x (l.take j ++ [u]) ∧ ¬low u).erase (en x (l.take (j + 1))) with hE
  have hmem : ∀ j u, u ∈ E j → u ≠ en x (l.take (j + 1)) ∧ IL G ℓ A x (l.take j ++ [u]) ∧ ¬low u :=
    fun j u hu => by
      rw [hE, mem_erase, mem_filter] at hu
      exact ⟨hu.1, hu.2.2⟩
  have hadj : ∀ j u, u ∈ E j → G.Adj (en x (l.take j)) u := fun j u hu =>
    (SL_snoc.1 (hmem j u hu).2.1.1).2.1
  have h1 : ∀ j, (ex G ℓ A x low (l.take j) : ℝ) - 1 ≤ ((E j).card : ℝ) := fun j => by
    have := Finset.pred_card_le_card_erase
      (s := univ.filter fun u => IL G ℓ A x (l.take j ++ [u]) ∧ ¬low u) (a := en x (l.take (j + 1)))
    rw [sub_le_iff_le_add]
    have h2 : ex G ℓ A x low (l.take j) ≤ (E j).card + 1 := by
      simp only [ex, hE]; omega
    exact_mod_cast h2
  have hdisj : ((Ico j₀ m : Finset ℕ) : Set ℕ).PairwiseDisjoint E := by
    have key : ∀ i j, i < j → j < m → Disjoint (E i) (E j) := fun i j hij hj =>
      Finset.disjoint_left.2 fun u hi hju =>
        ext_not_adj hij (by omega) (hmem j u hju).2.1 (hadj i u hi)
    intro i hi j hj hij
    have hi' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).2
    have hj' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hj)).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hj'
    · exact (key j i h hi').symm
  have hsub : (Ico j₀ m).biUnion E ⊆ (nbr G j₀ m x l).filter fun z => ℓ z ≠ 0 ∧ ¬low z := by
    intro u hu
    obtain ⟨j, hj, hju⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨hj0, hjm⟩ := Finset.mem_Ico.1 hj
    obtain ⟨hne, hIL, hlow⟩ := hmem j u hju
    obtain ⟨-, hau, hup, -, hu0⟩ := SL_snoc.1 hIL.1
    refine Finset.mem_filter.2 ⟨mem_nbr.2 ⟨fun hmemu => ?_, ⟨j, hj, hau⟩, fun i hi => ?_⟩, hu0, hlow⟩
    · obtain ⟨k, hk, rfl⟩ := exists_pos hmemu
      rcases lt_trichotomy k (j + 1) with h | h | h
      · refine hup ?_
        have := en_take_mem (x := x) (l.take j) k
        rwa [List.take_take, min_eq_left (by omega)] at this
      · exact hne (by rw [h])
      · exact pos_not_adj hl.2 h hk hau
    · exact ext_not_adj (lt_of_lt_of_le hi hj0) (by omega) hIL
  calc ∑ j ∈ Ico j₀ m, ((ex G ℓ A x low (l.take j) : ℝ) - 1)
      ≤ ∑ j ∈ Ico j₀ m, ((E j).card : ℝ) := Finset.sum_le_sum fun j _ => h1 j
    _ = (((Ico j₀ m).biUnion E).card : ℝ) := by
        rw [Finset.card_biUnion fun i hi j hj hij => hdisj hi hj hij]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

end CriticalMixing.HardCoreUpper.High
