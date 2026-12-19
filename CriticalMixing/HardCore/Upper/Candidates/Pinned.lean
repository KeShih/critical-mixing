import CriticalMixing.HardCore.Upper.Candidates.Compare

/-!
# The query with a pinned candidate, compared with the tree that lacks one subtree

`Pj` is the direct stack to the vertex whose subtree is removed: the candidate itself when it is vacant,
and its parent when it is occupied. `ideal` and `idealZ` are the marginals and the masses of the critical
tree without this subtree.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {t : ℝ} {lam : V → ℝ}
  {F : Finset V} {Q : St V}

/-! ## The ideal tree -/

/-- The marginal at a stack of the critical tree without the subtree at `Pj`. -/
def ideal (d : ℕ) (Pj p : List V) : ℝ :=
  if p <:+ Pj then pT (1 / d) (Pj.length - p.length) else 1 / d

/-- The derivative mass at a stack of the same tree. -/
def idealZ (d : ℕ) (Pj p : List V) : ℝ :=
  if p <:+ Pj then ZT (1 / d) (Pj.length - p.length) else 1

theorem ideal_mem (hd : 2 ≤ d) (Pj p : List V) : 0 ≤ ideal d Pj p ∧ ideal d Pj p ≤ qMax d := by
  unfold ideal
  split_ifs
  exacts [pT_mem hd _, ⟨(inv_d_pos hd).le, inv_d_le_qMax hd⟩]

theorem ideal_self (Pj : List V) : ideal d Pj Pj = 0 := by
  simp [ideal, pT]

theorem idealZ_self (Pj : List V) : idealZ d Pj Pj = 0 := by
  simp [idealZ, ZT_zero]

theorem idealZ_nonneg (hd : 2 ≤ d) (Pj p : List V) : 0 ≤ idealZ d Pj p := by
  unfold idealZ
  split_ifs
  exacts [ZT_nonneg (inv_d_pos hd) (inv_d_le hd) _, zero_le_one]

theorem half_le_ideal (hd : 2 ≤ d) {Pj p : List V} (h : ¬Pj <:+ p) :
    1 / (d : ℝ) / 2 ≤ ideal d Pj p := by
  unfold ideal
  split_ifs with h1
  · refine half_le_pT (inv_d_pos hd) (inv_d_le hd) ?_
    have h2 := h1.length_le
    by_contra hcon
    exact h (h1.eq_of_length (by omega) ▸ List.suffix_refl _)
  · have := inv_d_pos hd; linarith

theorem suffix_cons_unique {Pj p : List V} {u v : V} (h1 : u :: p <:+ Pj) (h2 : v :: p <:+ Pj) :
    u = v :=
  (List.cons.inj ((List.suffix_of_suffix_length_le h1 h2 (by simp)).eq_of_length (by simp))).1

theorem suffix_of_cons {Pj p : List V} {u : V} (h1 : u :: p <:+ Pj) : p <:+ Pj :=
  (List.suffix_cons u p).trans h1

theorem exists_next {E : Env V} (hE : E.OK) {Pj p : List V} (hP : E.Good Pj) (hp : p ≠ [])
    (h : p <:+ Pj) (hne : ¬Pj <:+ p) : ∃ c ∈ E.slots p, c :: p <:+ Pj := by
  obtain ⟨s, rfl⟩ := h
  have hs : s ≠ [] := by
    rintro rfl
    exact hne (by simp)
  obtain ⟨s', c, rfl⟩ : ∃ s' c, s = s' ++ [c] :=
    ⟨s.dropLast, s.getLast hs, (List.dropLast_append_getLast hs).symm⟩
  obtain ⟨v, q, rfl⟩ := List.exists_cons_of_ne_nil hp
  have h4 : (c :: v :: q) <:+ (s' ++ [c]) ++ v :: q := ⟨s', by simp⟩
  exact ⟨c, (hP.suffix h4 (by simp)).mem_slots hE, h4⟩

/-- The recursion for the ideal marginals. -/
theorem ideal_rec {E : Env V} (hE : E.OK) {Pj p : List V} (hP : E.Good Pj) (hp : p ≠ [])
    (hc : (E.slots p).card = E.d) (hne : ¬Pj <:+ p) :
    ideal E.d Pj p = par (lamC E.d) (E.slots p) fun i => ideal E.d Pj (i :: p) := by
  by_cases h : p <:+ Pj
  · obtain ⟨c, hcs, hc'⟩ := exists_next hE hP hp h hne
    have hlen := hc'.length_le
    rw [List.length_cons] at hlen
    obtain ⟨m, hm⟩ : ∃ m, Pj.length - p.length = m + 1 := ⟨Pj.length - p.length - 1, by omega⟩
    rw [par_step hE.two_le hc hcs (j := m), ideal, ite_eq_left h, hm]
    · rw [ideal, ite_eq_left hc', List.length_cons, show Pj.length - (p.length + 1) = m by omega]
    · intro k _ hk
      rw [ideal, ite_eq_right fun h' => hk (suffix_cons_unique h' hc')]
  · rw [par_fixed hE.two_le hc, ideal, ite_eq_right h]
    intro i _
    rw [ideal, ite_eq_right fun h' => h (suffix_of_cons h')]

/-- The recursion for the ideal masses. -/
theorem idealZ_rec {E : Env V} (hE : E.OK) {Pj p : List V} (hP : E.Good Pj) (hp : p ≠ [])
    (hc : (E.slots p).card = E.d) (hne : ¬Pj <:+ p) :
    ∑ i ∈ E.slots p, √(ideal E.d Pj p * ideal E.d Pj (i :: p)) * idealZ E.d Pj (i :: p) =
      idealZ E.d Pj p := by
  have hd2 : (2 : ℝ) ≤ E.d := by exact_mod_cast hE.two_le
  have hd0 : (0 : ℝ) < E.d := by linarith
  by_cases h : p <:+ Pj
  · obtain ⟨c, hcs, hc'⟩ := exists_next hE hP hp h hne
    have hlen := hc'.length_le
    rw [List.length_cons] at hlen
    obtain ⟨m, hm⟩ : ∃ m, Pj.length - p.length = m + 1 := ⟨Pj.length - p.length - 1, by omega⟩
    have e1 : ideal E.d Pj p = pT (1 / E.d) (m + 1) := by rw [ideal, ite_eq_left h, hm]
    have e2 : idealZ E.d Pj p = ZT (1 / E.d) (m + 1) := by rw [idealZ, ite_eq_left h, hm]
    have e3 : ideal E.d Pj (c :: p) = pT (1 / E.d) m := by
      rw [ideal, ite_eq_left hc', List.length_cons, show Pj.length - (p.length + 1) = m by omega]
    have e4 : idealZ E.d Pj (c :: p) = ZT (1 / E.d) m := by
      rw [idealZ, ite_eq_left hc', List.length_cons, show Pj.length - (p.length + 1) = m by omega]
    rw [← Finset.sum_erase_add _ _ hcs, e1, e2, e3, e4,
      Finset.sum_congr rfl (g := fun _ => √(pT (1 / E.d) (m + 1) * (1 / E.d)))]
    · rw [← ZT_succ (inv_d_pos hE.two_le) (inv_d_le hE.two_le) m, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hcs, hc, Nat.cast_sub (by have := hE.two_le; omega)]
      congr 2
      push_cast
      field_simp
    · intro k hk
      have hk' : ¬k :: p <:+ Pj := fun h' =>
        (Finset.ne_of_mem_erase hk) (suffix_cons_unique h' hc')
      rw [ideal, ite_eq_right hk', idealZ, ite_eq_right hk', mul_one]
  · have h1 : ∀ i ∈ E.slots p,
        √(ideal E.d Pj p * ideal E.d Pj (i :: p)) * idealZ E.d Pj (i :: p) = 1 / E.d := by
      intro i _
      have h' : ¬i :: p <:+ Pj := fun h' => h (suffix_of_cons h')
      rw [ideal, ite_eq_right h, ideal, ite_eq_right h', idealZ, ite_eq_right h', mul_one,
        Real.sqrt_mul_self (by positivity)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hc, nsmul_eq_mul, idealZ, ite_eq_right h]
    field_simp

/-! ## The pinned query -/

/-- What is used about the pin: the removed vertex is at distance at most `R` from the label, and
without a forced failure the remaining vertices are free. -/
structure Pin (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V)
    (F' : Finset V) (Pj : List V) : Prop where
  good : (testEnv G d t lam F Q).Good Pj
  length_le : Pj.length ≤ RB d t + 1
  two_le : 2 ≤ Pj.length
  removed : ∀ u q, Pj = u :: q → u ∉ F'
  free : ∀ u q, (testEnv G d t lam F Q).AllSafe (RB d t + 1) (u :: q) → ¬Pj <:+ u :: q → u ∈ F'

/-- The pin at a candidate. -/
theorem pin_of_cand (h : Regular G d t lam F Q) {z : V} (hz : z ∈ cand G d t F Q) (s : Bool) :
    ∃ Pj, Pin G d t lam F Q (pinFree G F z s) Pj ∧
      Pj.length + (if s then 1 else 0) = RB d t + 1 := by
  obtain ⟨P, hP, hl, hz⟩ := h.mem_cand.1 hz
  have hR := (RB_bounds h.two_le h.del_pos (by linarith [h.del_le]) h.d_le).1
  set E := testEnv G d t lam F Q with hE
  match P, hP, hl, hz with
  | [], hP, _, _ => exact absurd rfl hP.ne_nil
  | [a], _, hl, _ => simp at hl; omega
  | a :: v :: P, hP, hl, hz =>
    obtain rfl : a = z := by simpa using hz
    simp only [List.length_cons] at hl
    have hfree : ∀ u q, E.AllSafe (RB d t + 1) (u :: q) → ¬a :: v :: P <:+ u :: q →
        u ∈ F ∧ u ≠ a := fun u q hs hn => by
      have hg := (hs _ (List.suffix_refl _) (by simp)).good
      refine ⟨(hg.1.dom u List.mem_cons_self).2.1, ?_⟩
      rintro rfl
      refine hn ?_
      rw [hs.unique hP (by simp only [List.length_cons]; omega) rfl]
    cases s with
    | false =>
      refine ⟨a :: v :: P, ⟨hP, by simp only [List.length_cons]; omega, by simp, ?_, ?_⟩, by
        simp only [List.length_cons]; simpa using hl⟩
      · intro u q hu
        obtain rfl := (List.cons.inj hu).1
        simp [pinFree]
      · intro u q hs hn
        obtain ⟨h1, h2⟩ := hfree u q hs hn
        simp [pinFree, h1, h2]
    | true =>
      have hadj : G.Adj a v := (Env.good_cons_iff.1 hP).2.1
      refine ⟨v :: P, ⟨hP.tail, by simp only [List.length_cons]; omega, by
        simp only [List.length_cons]; omega, ?_, ?_⟩, by
        simp only [List.length_cons]; simpa using hl⟩
      · intro u q hu
        obtain rfl := (List.cons.inj hu).1
        simp [pinFree, hadj]
      · intro u q hs hn
        obtain ⟨h1, h2⟩ := hfree u q hs fun h' => hn ((List.suffix_cons _ _).trans h')
        simp only [pinFree, ite_true, Finset.mem_sdiff, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, not_or]
        refine ⟨h1, h2, fun hau => hn ?_⟩
        by_cases huv : u = v
        · subst huv
          rw [hs.unique hP.tail (by simp only [List.length_cons]; omega) rfl]
        · have hg := (h.safe (n := 1) hP (by simp only [List.length_cons]; omega)).2.2 u
            (Env.mem_slots_cons.2 ⟨huv, hau⟩)
          rw [hs.unique (q := u :: a :: v :: P) hg (by simp only [List.length_cons]; omega) rfl]
          exact ⟨[u, a], rfl⟩

section Compare

variable {F' : Finset V} {Pj : List V} {ρ₀ : V → Ord V} {fh : V → ℝ} {C : ℝ}

/-- The slots of the common tree below the stack `p₀`: everything below the removed vertex is cut. -/
def slotsP (E : Env V) (Pj p₀ w : List V) : Finset V :=
  if E.Good (w.reverse ++ p₀) ∧ w.reverse ++ p₀ ≠ Pj then E.slots (w.reverse ++ p₀) else ∅

theorem st_concat (w p₀ : List V) (i : V) : (w ++ [i]).reverse ++ p₀ = i :: (w.reverse ++ p₀) := by
  simp

theorem reach_suffix {E : Env V} {p₀ : List V} (h0 : ¬Pj <:+ p₀) {w : List V}
    (hw : Reach (slotsP E Pj p₀) w) :
    ¬Pj <:+ w.reverse ++ p₀ ∨ w.reverse ++ p₀ = Pj := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl h0
  | append_singleton w i ih =>
    obtain ⟨h1, h2⟩ := reach_concat.1 hw
    rw [st_concat]
    have h3 : E.Good (w.reverse ++ p₀) ∧ w.reverse ++ p₀ ≠ Pj := by
      by_contra hcon
      rw [slotsP, ite_eq_right hcon] at h2
      simp at h2
    have h4 := (ih h1).resolve_right h3.2
    by_cases h5 : Pj <:+ i :: (w.reverse ++ p₀)
    · rcases List.suffix_cons_iff.1 h5 with h6 | h6
      exacts [Or.inr h6.symm, absurd h6 h4]
    · exact Or.inl h5

/-- The marginals of the pinned query are close to those of the ideal tree at each of the first
`R + 3` levels. -/
theorem val_close (hT : TreeCmp C) (hC : 0 < C) (hW : WeitzRecursion) (h : Regular G d t lam F Q)
    (ht : 0 < t) (ht' : t ≤ del t ^ 160) (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d)
    (hP : Pin G d t lam F Q F' Pj) (hh : ∀ v, |fh v| ≤ rt t / 2) {p₀ : List V}
    (hg : (testEnv G d t lam F Q).Good p₀) (hlen : p₀.length ≤ RB d t + 3) (h0 : ¬Pj <:+ p₀) :
    |msg d ((testEnv G d t lam F Q).val ρ₀ (fld (freeAct lam (rt t) F') fh) p₀) -
      msg d (ideal d Pj p₀)| ≤ C * (12 * del t ^ 50) := by
  set E := testEnv G d t lam F Q with hEdef
  set ℓ := fld (freeAct lam (rt t) F') fh with hℓdef
  have hE : E.OK := h.ok
  have hℓ : ∀ v, 0 ≤ ℓ v := act_nonneg hl
  have hℓ' : ∀ v, ℓ v ≤ lamC d := act_le h.two_le ht hl hl' hh
  set st : List V → List V := fun w => w.reverse ++ p₀ with hst
  set S := slotsP E Pj p₀ with hS
  set Bad : List V → Prop := fun w => ¬Reach S w ∨ ¬E.Safe (RB d t + 1) (st w) with hBad
  have hne : ∀ w, st w ≠ [] := fun w hw => hg.ne_nil (List.append_eq_nil_iff.1 hw).2
  have hlast : ∀ w, (st w).getLast? = some E.y := fun w => by
    rw [hst, List.getLast?_append_of_ne_nil _ hg.ne_nil]; exact hg.2
  obtain ⟨hk, hk1, -, -⟩ := kB_bounds h.two_le h.del_pos h.del_le h.d_le
  have hSsub : ∀ w, S w ⊆ E.slots (st w) := fun w => by
    rw [hS, slotsP]; split_ifs <;> simp [hst]
  have hScard : ∀ w, (S w).card ≤ d := fun w => by
    rw [hS, slotsP]
    split_ifs with h1
    · exact Env.card_slots_le hE h1.1
    · simp
  have hsafe : ∀ w, (∀ w', w' <+: w → ¬Bad w') →
      Reach S w ∧ E.AllSafe (RB d t + 1) (st w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      have h1 : E.AllSafe (RB d t + 1) p₀ := h.allSafe hg (by omega)
      exact fun _ => ⟨reach_nil, h1⟩
    | append_singleton w i ih =>
      intro hw
      have h1 := ih fun w' hw' => hw w' (hw'.trans (List.prefix_append _ _))
      have h2 := hw _ (List.prefix_refl _)
      simp only [hBad, not_or, not_not] at h2
      refine ⟨h2.1, ?_⟩
      have e : st (w ++ [i]) = i :: st w := st_concat w p₀ i
      rw [e] at h2 ⊢
      exact Env.allSafe_cons.2 ⟨h2.2, h1.2⟩
  have hstop : stopM d S Bad (kB d t) [] ≤ (d : ℝ) ^ (2 * RB d t + 3) * (2 * del t ^ 220) := by
    have h1 := Env.stopM_le hE (RB d t + 1) (S := S) (Bad := Bad) st (Reach S) (fun w _ => hne w)
      (fun w hw => by simp only [hBad, hw, not_true, false_or])
      (fun w hw _ i hi => ⟨reach_concat.2 ⟨hw, hi⟩, st_concat w p₀ i, hSsub w hi⟩)
      (kB d t) [] reach_nil
    refine h1.trans ?_
    obtain ⟨j, hj⟩ : ∃ j, p₀.length = j + 1 :=
      ⟨p₀.length - 1, by have := List.length_pos_iff.2 hg.ne_nil; omega⟩
    have h2 := h.counting (n := RB d t + 1 + kB d t) hg hj (by omega)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by have := h.two_le; omega : 1 ≤ d)
    have h3 : (0 : ℝ) ≤ 2 * del t ^ 220 := mul_nonneg (by norm_num) (pow_nonneg h.del_pos.le _)
    calc (d : ℝ) ^ (RB d t + 1) * (1 - E.mass (RB d t + 1 + kB d t) (st []))
        ≤ (d : ℝ) ^ (RB d t + 1) * ((d : ℝ) ^ j * (2 * del t ^ 220)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      _ = (d : ℝ) ^ (RB d t + 1 + j) * (2 * del t ^ 220) := by rw [← mul_assoc, ← pow_add]
      _ ≤ (d : ℝ) ^ (2 * RB d t + 3) * (2 * del t ^ 220) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by omega)) h3
  have key := hT d h.two_le V S ((hScard []).trans (Nat.le_succ d)) (fun w _ => hScard w)
    (fun w => cut ℓ (E.qry ρ₀ (st w)).1 (E.qry ρ₀ (st w)).2)
    (fun w => if st w = Pj then 0 else lamC d) (fun w => E.val ρ₀ ℓ (st w))
    (fun w => ideal d Pj (st w)) Bad (kB d t) (gB t) hk1
    (gB_bounds h.del_pos h.del_le ht ht').1 ?_ ?_ ?_
  · refine key.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact loss_error h.two_le h.del_pos h.del_le h.d_le ht ht' hstop
  · intro w
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold cut; split_ifs <;> [exact le_rfl; exact hℓ _]
    · unfold cut; split_ifs <;> [exact (lamC_pos h.two_le).le; exact hℓ' _]
    · split_ifs <;> [exact le_rfl; exact (lamC_pos h.two_le).le]
    · split_ifs <;> [exact (lamC_pos h.two_le).le; exact le_rfl]
  · intro w
    obtain ⟨h1, h2⟩ := Env.val_mem (E := E) (ρ₀ := ρ₀) hW hℓ h.two_le hℓ' (st w)
    obtain ⟨h3, h4⟩ := ideal_mem h.two_le Pj (st w)
    exact ⟨h1, h2, h3, h4⟩
  · intro w _ hw
    obtain ⟨hr, hs⟩ := hsafe w hw
    obtain ⟨u, q, huq⟩ := List.exists_cons_of_ne_nil (hne w)
    have hsw : E.Safe (RB d t + 1) (st w) := hs _ (List.suffix_refl _) (hne w)
    have hgw : E.Good (u :: q) := huq ▸ hsw.good
    have hact : cut ℓ (E.qry ρ₀ (st w)).1 (E.qry ρ₀ (st w)).2 = ℓ u := by
      rw [huq]; exact Env.cut_qry hE.disj hgw
    have hstc : ∀ i, st (w ++ [i]) = i :: st w := st_concat w p₀
    by_cases hj : st w = Pj
    · have hzero : ℓ u = 0 := act_off (hP.removed u q (hj ▸ huq))
      have hval : E.val ρ₀ ℓ (st w) = 0 := by
        rw [huq, Env.val_rec hW hℓ hgw.2, ← huq, hact, hzero, par_zero]
      refine ⟨?_, ?_, Or.inl ⟨hact.trans hzero, by simp [hj]⟩⟩
      · simp only [hval, hact, hzero, par_zero]
      · simp only [hj, ite_true, par_zero, ideal_self]
    · have hnot : ¬Pj <:+ st w := (reach_suffix h0 hr).resolve_right hj
      have hSw : S w = E.slots (st w) := by
        rw [hS, slotsP, ite_eq_left ⟨hsw.good, hj⟩]
      refine ⟨?_, ?_, Or.inr ?_⟩
      · simp only [hstc, hSw]
        rw [huq]
        exact Env.val_rec hW hℓ hgw.2
      · simp only [hstc, hSw, ite_eq_right hj]
        exact ideal_rec hE hP.good (hne w) hsw.2.1 hnot
      · have hu : u ∈ F' := hP.free u q (huq ▸ hs) (huq ▸ hnot)
        have h5 := act_log h.two_le ht h.del_pos h.del_le hl' hh hu
          (hgw.1.dom u List.mem_cons_self).2.2
        simp only [hact, ite_eq_right hj]
        exact ⟨h5.1, lamC_pos h.two_le, h5.2⟩

end Compare

end CriticalMixing.HardCoreUpper.Candidates
