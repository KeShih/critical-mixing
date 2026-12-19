import CriticalMixing.Ising.Upper.Influence.Deficit

/-!
# Side branches have distinct labels (Step 2)

Fix a path `x` with `m = x.length - 1` edges and a set `Bad` of nodes. A position `q ∈ [L, m)` is retained if no
bad position `i ≥ 1` of the path is within distance `L` of it. `sideF G x q j` is the set of descendants of the
node at position `q` at depth `j` that leave the path there.

* `side_inj`: if the nodes that are not bad are clean to depth `2 L`, the labels of all side nodes at retained
  positions and depths `1, ..., L` are distinct.
* `side_off`: these labels are not on the path.
* `side_card`: at least `(d - 1) d ^ (j - 1)` side nodes at each retained position and depth `j`.
* `omitted_le`: the number of omitted positions.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The current vertices of two nodes are within distance `n`. -/
def near (G : SimpleGraph V) (n : ℕ) (x y : List V) : Prop :=
  ∃ a ∈ x.head?, ∃ c ∈ y.head?, Near G n a c

/-- The retained positions. -/
def ret (G : SimpleGraph V) (Bad : List V → Prop) (L : ℕ) (x : List V) : Finset ℕ :=
  (Ico L (x.length - 1)).filter fun q =>
    ∀ i ∈ Icc 1 (x.length - 1), Bad (pre x i) → ¬near G L (pre x i) (pre x q)

/-- The side nodes at depth `j` from position `q`. -/
def sideF (G : SimpleGraph V) (x : List V) (q j : ℕ) : Finset (List V) :=
  (desc G j (pre x q)).filter fun y => ¬pre x (q + 1) <:+ y

theorem mem_ret {Bad : List V → Prop} {L : ℕ} {x : List V} {q : ℕ} : q ∈ ret G Bad L x ↔
    (L ≤ q ∧ q < x.length - 1) ∧
      ∀ i ∈ Icc 1 (x.length - 1), Bad (pre x i) → ¬near G L (pre x i) (pre x q) := by
  simp only [ret, Finset.mem_filter, Finset.mem_Ico]

theorem near_of_suffix' {n : ℕ} {x y : List V} (hy : y.IsChain G.Adj) (hx : x ≠ []) (h : x <:+ y)
    (hl : y.length ≤ x.length + n) : near G n y x := by
  cases x with
  | nil => exact absurd rfl hx
  | cons c t =>
    cases y with
    | nil => simp at h
    | cons a l => exact ⟨a, rfl, c, rfl, near_of_suffix l a n hy h hl⟩

theorem near_symm {n : ℕ} {x y : List V} (h : near G n x y) : near G n y x := by
  obtain ⟨a, ha, c, hc, h⟩ := h
  exact ⟨c, hc, a, ha, h.symm⟩

theorem near_congr {n : ℕ} {x x' y : List V} (h : x.head? = x'.head?) (h' : near G n x y) :
    near G n x' y := by rwa [near, ← h]

/-- Positions at distance at most `L` below a retained one are not bad. -/
theorem not_bad_of_le {Bad : List V → Prop} {L : ℕ} {x : List V} (hx : IsNode G x) {q i : ℕ}
    (hq : q ∈ ret G Bad L x) (h1 : 1 ≤ i) (hi : i ≤ q) (hL : q ≤ i + L) : ¬Bad (pre x i) := by
  obtain ⟨⟨-, h2⟩, h3⟩ := mem_ret.1 hq
  intro hB
  refine h3 i (Finset.mem_Icc.2 ⟨h1, by omega⟩) hB ?_
  refine near_symm (near_of_suffix' (hx.pre (by omega)).2.1 (pre_ne_nil (by omega))
    (pre_suffix_pre hi (by omega)) ?_)
  rw [length_pre (by omega), length_pre (by omega)]; omega

/-- A simple list that contains another one with the same head as a suffix equals it. -/
theorem eq_of_suffix_head {x y : List V} (hy : y.Nodup) (h : x <:+ y) (hx : x ≠ [])
    (hh : x.head? = y.head?) : x = y := by
  cases x with
  | nil => exact absurd rfl hx
  | cons c t =>
    cases y with
    | nil => simp at h
    | cons a l =>
      rcases List.suffix_cons_iff.1 h with h' | h'
      · exact h'
      · simp only [List.head?_cons, Option.some.injEq] at hh
        have h2 : c ∈ l := h'.subset List.mem_cons_self
        exact absurd (hh ▸ h2) (List.nodup_cons.1 hy).1

theorem side_inj_aux (hG : ∀ v, G.degree v ≤ d + 1) {Bad : List V → Prop} {L : ℕ} {x : List V}
    (hx : IsNode G x)
    (hcl : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → Clean d G (2 * L) (pre x i))
    {q : ℕ} (hq : q ∈ ret G Bad L x) (w : List V) : ∀ (w' : List V) (q' : ℕ),
      (w' = [] ∨ q' ∈ ret G Bad L x) → q ≤ q' → q' < x.length → w.length ≤ L → w'.length ≤ L →
      IsNode G (w ++ pre x q) → IsNode G (w' ++ pre x q') → ¬pre x (q + 1) <:+ w ++ pre x q →
      (w ++ pre x q).head? = (w' ++ pre x q').head? → w ++ pre x q = w' ++ pre x q' := by
  have hqx : q < x.length := by have := (mem_ret.1 hq).1.2; omega
  induction w with
  | nil =>
    intro w' q' _ hqq hq' _ _ _ hy' _ hh
    exact eq_of_suffix_head hy'.1
      ((pre_suffix_pre hqq hq').trans (List.suffix_append _ _)) (pre_ne_nil hqx) hh
  | cons z w ih =>
    intro w' q' hret hqq hq' hw hw' hy hy' hside hh
    have hPP : pre x q <:+ w' ++ pre x q' := (pre_suffix_pre hqq hq').trans (List.suffix_append _ _)
    rw [List.length_cons] at hw
    -- the second node starts with `z :: p'`
    obtain ⟨p, s, hps⟩ : ∃ p s, w ++ pre x q = p :: s :=
      List.exists_cons_of_ne_nil (by simp [pre_ne_nil hqx])
    have hz : z ∉ w ++ pre x q := (List.nodup_cons.1 hy.1).1
    obtain ⟨t', ht'⟩ : ∃ t', w' ++ pre x q' = z :: t' := by
      cases h : w' ++ pre x q' with
      | nil => exact absurd h hy'.2.2
      | cons a t => rw [h] at hh; simp at hh; exact ⟨t, by rw [hh]⟩
    have hPt : pre x q <:+ t' := by
      rw [ht'] at hPP
      rcases List.suffix_cons_iff.1 hPP with h | h
      · exact absurd (by rw [h]; simp) hz
      · exact h
    obtain ⟨p', t, rfl⟩ : ∃ p' t, t' = p' :: t := List.exists_cons_of_ne_nil fun h => by
      rw [h] at hPt; exact pre_ne_nil hqx (List.suffix_nil.1 hPt)
    have hy0 : IsNode G (w ++ pre x q) :=
      hy.of_suffix (List.suffix_cons z _) (by rw [hps]; simp)
    by_cases hpp : p = p'
    · -- the predecessors agree: remove the common head
      subst hpp
      suffices h : w ++ pre x q = p :: t by rw [List.cons_append, h, ht']
      have hside' : ¬pre x (q + 1) <:+ w ++ pre x q := fun h =>
        hside (h.trans (List.suffix_cons z _))
      cases w' with
      | cons z' w' =>
        rw [List.cons_append] at ht'
        obtain ⟨rfl, h2⟩ := List.cons.inj ht'
        rw [← h2]
        refine ih w' q' (hret.imp (by simp) id) hqq hq' (by omega)
          (by rw [List.length_cons] at hw'; omega) hy0 ?_ hside' (by rw [hps, h2]; rfl)
        exact hy'.of_suffix (List.suffix_cons z' _) (by rw [h2]; simp)
      | nil =>
        rw [List.nil_append] at ht'
        have hlen := length_pre hq'
        rw [ht'] at hlen
        simp only [List.length_cons] at hlen
        obtain ⟨q₁, rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
        obtain ⟨v, hv⟩ := pre_succ hq'
        rw [hv] at ht'
        obtain ⟨-, h2⟩ := List.cons.inj ht'
        rw [← h2]
        have hne : q ≠ q₁ + 1 := by
          rintro rfl
          rw [hv, h2] at hPt
          have := hPt.length_le
          simp at this
        refine (ih [] q₁ (Or.inl rfl) (by omega) (by omega) (by omega) (by simp) hy0 ?_ hside' ?_).trans
          (List.nil_append _)
        · rw [List.nil_append]; exact hx.pre (by omega)
        · rw [hps, List.nil_append, h2]; rfl
    · -- otherwise walk back along the first branch
      exfalso
      have hq1 : 1 ≤ q' := by
        rcases hret with h | h
        · rw [h, List.nil_append] at ht'
          have := length_pre hq'
          rw [ht'] at this
          simp only [List.length_cons] at this
          omega
        · have := (mem_ret.1 h).1.1; omega
      have hbad : ¬Bad (pre x q') := by
        rcases hret with h | h
        · intro hB
          refine (mem_ret.1 hq).2 q' (Finset.mem_Icc.2 ⟨hq1, by omega⟩) hB ?_
          refine near_congr (x := z :: w ++ pre x q) ?_ (near_of_suffix' hy.2.1 (pre_ne_nil hqx)
            (List.suffix_append _ _) ?_)
          · rw [hh, h, List.nil_append]
          · rw [List.length_append, List.length_cons]; omega
        · exact not_bad_of_le hx h hq1 le_rfl (by omega)
      have hc1 := hcl q' (Finset.mem_Icc.2 ⟨hq1, by omega⟩) hbad
      have hc2 : Clean d G (w.length + 1) (w' ++ pre x q') := by
        refine Clean.desc (k := w'.length) (hc1.mono (by omega)) ?_
        exact (mem_desc (hx.pre hq')).2 ⟨hy', List.suffix_append _ _, by
          rw [List.length_append, add_comm]⟩
      rw [ht'] at hc2 hy'
      obtain ⟨v, s', hv⟩ : ∃ v s', pre x q = v :: s' := List.exists_cons_of_ne_nil (pre_ne_nil hqx)
      have e : z :: w ++ pre x q = (z :: (w ++ [v])) ++ s' := by rw [hv]; simp
      have hpref : (z :: (w ++ [v])) <+: z :: w ++ pre x q := ⟨s', e.symm⟩
      have hhead : (w ++ [v]).head? ≠ some p' := by
        have : (w ++ [v]).head? = (w ++ pre x q).head? := by
          rw [hv]; cases w <;> simp
        rw [this, hps]
        simpa using hpp
      have h := walk_back hG (w.length + 1) z p' t (w ++ [v]) hy' hc2 (hy.1.sublist hpref.sublist)
        (hy.2.1.prefix hpref) (by simp) hhead v (by simp)
      refine h (List.mem_cons_of_mem _ (hPt.subset ?_))
      rw [hv]; simp

variable {Bad : List V → Prop} {L : ℕ} {x : List V}

theorem mem_sideF {q j : ℕ} (hx : IsNode G x) (hq : q < x.length) {y : List V} :
    y ∈ sideF G x q j ↔ ∃ w : List V, y = w ++ pre x q ∧ w.length = j ∧ IsNode G y ∧
      ¬pre x (q + 1) <:+ y := by
  rw [sideF, Finset.mem_filter, mem_desc (hx.pre hq)]
  constructor
  · rintro ⟨⟨h1, ⟨w, rfl⟩, h3⟩, h4⟩
    exact ⟨w, rfl, by rw [List.length_append] at h3; omega, h1, h4⟩
  · rintro ⟨w, rfl, h1, h2, h3⟩
    exact ⟨⟨h2, List.suffix_append _ _, by rw [List.length_append]; omega⟩, h3⟩

/-- **The side labels are distinct.** -/
theorem side_inj (hG : ∀ v, G.degree v ≤ d + 1) (hx : IsNode G x)
    (hcl : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → Clean d G (2 * L) (pre x i)) {q q' j j' : ℕ}
    (hq : q ∈ ret G Bad L x) (hq' : q' ∈ ret G Bad L x) (hj : j ≤ L) (hj' : j' ≤ L) {y y' : List V}
    (hy : y ∈ sideF G x q j) (hy' : y' ∈ sideF G x q' j') (hh : y.head? = y'.head?) :
    q = q' ∧ j = j' ∧ y = y' := by
  have key : ∀ {q q' j j' : ℕ} {y y' : List V}, q ∈ ret G Bad L x → q' ∈ ret G Bad L x → j ≤ L →
      j' ≤ L → y ∈ sideF G x q j → y' ∈ sideF G x q' j' → y.head? = y'.head? → q ≤ q' →
        q = q' ∧ j = j' ∧ y = y' := by
    intro q q' j j' y y' hq hq' hj hj' hy hy' hh hqq
    have h1 := (mem_ret.1 hq).1.2
    have h2 := (mem_ret.1 hq').1.2
    obtain ⟨w, rfl, hw, hn, hs⟩ := (mem_sideF hx (by omega)).1 hy
    obtain ⟨w', rfl, hw', hn', hs'⟩ := (mem_sideF hx (by omega)).1 hy'
    have h := side_inj_aux hG hx hcl hq w w' q' (Or.inr hq') hqq (by omega) (by omega) (by omega)
      hn hn' hs hh
    have hqe : q = q' := by
      by_contra hne
      refine hs ?_
      rw [h]
      exact (pre_suffix_pre (by omega) (by omega)).trans (List.suffix_append _ _)
    subst hqe
    refine ⟨rfl, ?_, h⟩
    have := congrArg List.length h
    simp only [List.length_append] at this
    omega
  rcases le_total q q' with h | h
  · exact key hq hq' hj hj' hy hy' hh h
  · obtain ⟨h1, h2, h3⟩ := key hq' hq hj' hj hy' hy hh.symm h
    exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- **The side labels are off the path.** -/
theorem side_off (hG : ∀ v, G.degree v ≤ d + 1) (hx : IsNode G x)
    (hcl : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → Clean d G (2 * L) (pre x i)) {q j : ℕ}
    (hq : q ∈ ret G Bad L x) (h1 : 1 ≤ j) (hj : j ≤ L) {y : List V} (hy : y ∈ sideF G x q j) {i : ℕ}
    (hi : i < x.length) : y.head? ≠ (pre x i).head? := by
  have hqx := (mem_ret.1 hq).1.2
  obtain ⟨w, rfl, hw, hn, hs⟩ := (mem_sideF hx (by omega)).1 hy
  intro hh
  rcases le_or_gt i q with h | h
  · have hsuf : pre x i <:+ w ++ pre x q :=
      (pre_suffix_pre h (by omega)).trans (List.suffix_append _ _)
    have h2 := eq_of_suffix_head hn.1 hsuf (pre_ne_nil hi) hh.symm
    have h3 := congrArg List.length h2
    rw [List.length_append, length_pre hi, length_pre (by omega)] at h3
    omega
  · have h2 := side_inj_aux hG hx hcl hq w [] i (Or.inl rfl) h.le hi (by omega) (by simp) hn
      (by rw [List.nil_append]; exact hx.pre hi) hs (by rw [List.nil_append]; exact hh)
    refine hs ?_
    rw [h2, List.nil_append]
    exact pre_suffix_pre (by omega) hi

/-- **The number of side nodes.** -/
theorem side_card (_hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hx : IsNode G x)
    (hcl : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → Clean d G (2 * L) (pre x i)) {q j : ℕ}
    (hq : q ∈ ret G Bad L x) (h1 : 1 ≤ j) (hj : j ≤ L) :
    ((d : ℝ) - 1) * (d : ℝ) ^ (j - 1) ≤ (sideF G x q j).card := by
  obtain ⟨⟨h2, h3⟩, -⟩ := mem_ret.1 hq
  have hc := (hcl q (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (not_bad_of_le hx hq (by omega) le_rfl (by omega))).mono (by omega : j ≤ 2 * L)
  have h4 := card_desc_clean j hc
  have h5 : ((desc G j (pre x q)).filter fun y => pre x (q + 1) <:+ y).card ≤ d ^ (j - 1) := by
    refine (Finset.card_le_card fun y hy => ?_).trans (card_desc_le hG (j - 1)
      (hx.pre (by omega : q + 1 < x.length)) (by rw [length_pre (by omega)]; omega))
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨hn, -, hl⟩ := (mem_desc (hx.pre (by omega))).1 hy1
    refine mem_desc_of_suffix (pre_ne_nil (by omega)) hn hy2 ?_
    rw [hl, length_pre (by omega), length_pre (by omega)]; omega
  have h6 := Finset.card_filter_add_card_filter_not (s := desc G j (pre x q))
    (fun y => pre x (q + 1) <:+ y)
  rw [h4] at h6
  have h7 : d ^ j ≤ d ^ (j - 1) + (sideF G x q j).card := by
    rw [sideF]; omega
  have h8 : (d : ℝ) ^ j ≤ (d : ℝ) ^ (j - 1) + (sideF G x q j).card := by exact_mod_cast h7
  have h9 : (d : ℝ) ^ j = (d : ℝ) ^ (j - 1) * d := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  linarith

/-- **The number of omitted positions.** -/
theorem omitted_le (hG : ∀ v, G.degree v ≤ d + 1) (hx : IsNode G x) :
    ((x.length - 1 : ℕ) : ℝ) - (ret G Bad L x).card ≤
      L + (d + 2) ^ L * ∑ i ∈ Icc 1 (x.length - 1), if Bad (pre x i) then 1 else 0 := by
  set m := x.length - 1 with hm
  set I := (Icc 1 m).filter fun i => Bad (pre x i) with hI
  have hx0 : 0 < x.length := List.length_pos_of_ne_nil hx.2.2
  have hsub : range m ⊆ (ret G Bad L x ∪ range L) ∪
      I.biUnion fun i => (range m).filter fun q => near G L (pre x i) (pre x q) := by
    intro q hq
    rw [Finset.mem_range] at hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    by_cases h1 : q < L
    · exact Or.inl (Or.inr h1)
    by_cases h2 : ∃ i ∈ I, near G L (pre x i) (pre x q)
    · obtain ⟨i, hi, h⟩ := h2
      exact Or.inr ⟨i, hi, hq, h⟩
    · refine Or.inl (Or.inl (mem_ret.2 ⟨⟨by omega, hq⟩, fun i hi hB h => h2 ⟨i, ?_, h⟩⟩))
      exact Finset.mem_filter.2 ⟨hi, hB⟩
  have hball : ∀ i ∈ I, ((range m).filter fun q => near G L (pre x i) (pre x q)).card ≤
      (d + 2) ^ L := by
    intro i hi
    obtain ⟨a, ha⟩ : ∃ a, (pre x i).head? = some a := by
      have h0 : i < x.length := by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).2; omega
      obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil (pre_ne_nil h0)
      exact ⟨a, by rw [h]; rfl⟩
    refine le_trans ?_ (card_ball_le hG L a)
    rw [← Finset.card_image_of_injective (univ.filter (Near G L a)) (Option.some_injective V)]
    refine Finset.card_le_card_of_injOn (fun q => (pre x q).head?) ?_ ?_
    · intro q hq
      obtain ⟨a', ha', c, hc, h⟩ := (Finset.mem_filter.1 hq).2
      rw [ha] at ha'
      have e : a = a' := by simpa using ha'
      subst e
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨mem_univ _, h⟩, hc.symm⟩)
    · intro q hq q' hq' h
      have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hq).1
      have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hq').1
      simp only at h
      have key : ∀ {q q' : ℕ}, q ≤ q' → q' < m → (pre x q).head? = (pre x q').head? → q = q' := by
        intro q q' hqq h2 h
        have := eq_of_suffix_head (hx.pre (by omega : q' < x.length)).1
          (pre_suffix_pre hqq (by omega)) (pre_ne_nil (by omega)) h
        have := congrArg List.length this
        rw [length_pre (by omega), length_pre (by omega)] at this
        omega
      rcases le_total q q' with h3 | h3
      · exact key h3 h2 h
      · exact (key h3 h1 h.symm).symm
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le (ret G Bad L x)
    (range L)) (Finset.card_biUnion_le_card_mul I _ _ hball))
  rw [Finset.card_range] at h1
  simp only [Finset.card_range] at h2
  have h3 : (m : ℝ) ≤ (ret G Bad L x).card + L + I.card * ((d : ℝ) + 2) ^ L := by
    exact_mod_cast h1.trans h2
  have h4 : ∑ i ∈ Icc 1 m, (if Bad (pre x i) then (1 : ℝ) else 0) = I.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h4]
  linarith

end CriticalMixing.IsingUpper.Influence
