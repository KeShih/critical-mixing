import CriticalMixing.HardCore.Upper.Candidates.Reverse

/-!
# The marginal (8.4) at a candidate

The recursion from the candidate `z` in the full free graph is compared with the full critical tree whose
root has `d + 1` children. A walk from `z` is stopped when a failure can be forced at the attached stack
from the label, or when it has followed the direct path back to the label.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {t : ℝ} {lam : V → ℝ}
  {F : Finset V} {Q : St V}

/-- The walk from the candidate in the full free graph. -/
def rootEnv (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (z : V) : Env V where
  G := G
  d := d
  D w := w ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam w
  U := ∅
  y := z

/-- The slots of a walk from the candidate. -/
def slotsR (Ez : Env V) (z : V) (w : List V) : Finset V :=
  if (w.reverse ++ [z]).IsChain Ez.G.Adj then Ez.slots (w.reverse ++ [z]) else ∅

/-- The bad words for the walk from the candidate. -/
def BadR (E Ez : Env V) (n : ℕ) (P : List V) (z : V) (w : List V) : Prop :=
  ¬Reach (slotsR Ez z) w ∨ ¬E.Safe n (zc P (w.reverse ++ [z])) ∨ zc P (w.reverse ++ [z]) = [E.y]

section Walk

variable {P : List V} {z : V}

/-- What is used about the direct path. -/
structure Direct (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V)
    (P : List V) (z : V) : Prop where
  good : (testEnv G d t lam F Q).Good P
  length_eq : P.length = RB d t + 1
  head_eq : P.head? = some z

theorem word_concat (w : List V) (i z : V) :
    (w ++ [i]).reverse ++ [z] = i :: (w.reverse ++ [z]) := by simp

theorem slotsR_subset {Ez : Env V} (w : List V) : slotsR Ez z w ⊆ Ez.slots (w.reverse ++ [z]) := by
  unfold slotsR; split_ifs <;> simp

/-- Admissible slots are neighbours of the head other than the previous vertex. -/
theorem mem_slots_ne {Ez : Env V} {q : List V} {i : V} (hi : i ∈ Ez.slots q) :
    q.tail.head? ≠ some i ∧ ∀ u, q.head? = some u → Ez.G.Adj u i := by
  match q, hi with
  | [], hi => simp [Env.slots] at hi
  | [v], hi =>
    refine ⟨by simp, fun u hu => ?_⟩
    obtain rfl : v = u := by simpa using hu
    exact (Env.mem_slots_singleton.1 hi).1
  | v :: w :: q, hi =>
    obtain ⟨h1, h2⟩ := Env.mem_slots_cons.1 hi
    refine ⟨fun h => h1 ?_, fun u hu => ?_⟩
    · simpa using h.symm
    · obtain rfl : v = u := by simpa using hu
      exact h2

theorem head_ne_of_tail {a i : V} {s : List V} (h : (a :: s).tail.head? ≠ some i) :
    s.head? ≠ some i := h

/-- Without a bad prefix the walk splits, and no failure can be forced along the attached stack. -/
theorem split_of_word (h : Regular G d t lam F Q) (hP : Direct G d t lam F Q P z) {w : List V}
    (hw : ∀ w', w' <+: w →
      ¬BadR (testEnv G d t lam F Q) (rootEnv G d t lam F z) (RB d t + 1) P z w') :
    ∃ r a s s', Split P (w.reverse ++ [z]) (zc P (w.reverse ++ [z])) r a s s' ∧
      (testEnv G d t lam F Q).AllSafe (RB d t + 1) (zc P (w.reverse ++ [z])) := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil hP.good.ne_nil
    obtain rfl : a = z := by simpa using hP.head_eq
    refine ⟨[], a, [], P', ?_, ?_⟩
    · exact split_path (by simp)
    · have h1 := h.allSafe (n := RB d t + 1) hP.good (by rw [hP.length_eq]; omega)
      exact h1
  | append_singleton w i ih =>
    obtain ⟨r, a, s, s', h1, h2⟩ := ih fun w' hw' => hw w' (hw'.trans (List.prefix_append _ _))
    have h3 := hw _ (List.prefix_refl _)
    simp only [BadR, not_or, not_not] at h3
    obtain ⟨h4, h5, -⟩ := h3
    have hi := slotsR_subset w (reach_concat.1 h4).2
    obtain ⟨h6, -⟩ := mem_slots_ne hi
    rw [word_concat] at h5 ⊢
    by_cases hr : r = []
    · subst hr
      have e1 : w.reverse ++ [z] = a :: s := h1.q_eq
      have e2 : zc P (w.reverse ++ [z]) = a :: s' := h1.p_eq
      rw [e1] at h6 h5 ⊢
      rw [e2] at h2
      by_cases h7 : s'.head? = some i
      · obtain ⟨b, s'', rfl⟩ : ∃ b s'', s' = b :: s'' := by
          cases s' with
          | nil => simp at h7
          | cons b s'' => exact ⟨b, s'', rfl⟩
        obtain rfl : b = i := by simpa using h7
        have h8 : P = (a :: s).reverse ++ b :: s'' := by rw [h1.path]; simp
        rw [zc_path h8]
        exact ⟨[], b, a :: s, s'', split_path h8, h2.suffix (List.suffix_cons _ _)⟩
      · obtain ⟨h8, h9⟩ := leave_step h1.path (head_ne_of_tail h6) h7
        rw [h9] at h5 ⊢
        exact ⟨[i], a, s, s', h8, Env.allSafe_cons.2 ⟨h5, h2⟩⟩
    · obtain ⟨h8, h9⟩ := later_step h1 hr rfl h6
      rw [h9] at h5 ⊢
      exact ⟨i :: r, a, s, s', h8, Env.allSafe_cons.2 ⟨h5, h2⟩⟩

/-- The probability of a stop at a word on the direct path with `#s'` edges left to the label. -/
theorem stop_le (h : Regular G d t lam F Q) (hP : Direct G d t lam F Q P z) {s' : List V} :
    ∀ (k : ℕ) (w : List V) (a : V) (s : List V), w.reverse ++ [z] = a :: s →
      P = s.reverse ++ a :: s' → Reach (slotsR (rootEnv G d t lam F z) z) w → k ≤ kB d t →
      stopM d (slotsR (rootEnv G d t lam F z) z)
        (BadR (testEnv G d t lam F Q) (rootEnv G d t lam F z) (RB d t + 1) P z) k w ≤
        1 / (d : ℝ) ^ s'.length +
          s'.length * ((d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220)) := by
  set E := testEnv G d t lam F Q with hEdef
  set Ez := rootEnv G d t lam F z with hEz
  set S := slotsR Ez z with hS
  set Bad := BadR E Ez (RB d t + 1) P z with hBad
  have hE : E.OK := h.ok
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by have := h.two_le; omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hε : (0 : ℝ) ≤ 2 * del t ^ 220 := mul_nonneg (by norm_num) (pow_nonneg h.del_pos.le _)
  set X := (d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220) with hX
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg hd0.le _) hε
  obtain ⟨hk, -, -, -⟩ := kB_bounds h.two_le h.del_pos h.del_le h.d_le
  -- words that have left the direct path
  have hleft := Env.stopM_le hE (RB d t + 1) (S := S) (Bad := Bad)
    (fun w => zc P (w.reverse ++ [z]))
    (fun w => Reach S w ∧ ∃ r a s s', r ≠ [] ∧
      Split P (w.reverse ++ [z]) (zc P (w.reverse ++ [z])) r a s s')
    (fun w hw => by
      obtain ⟨-, r, a, s, s', -, h1⟩ := hw
      rw [h1.p_eq]; simp)
    (fun w hw => by
      obtain ⟨hw, r, a, s, s', hr, h1⟩ := hw
      have h2 : zc P (w.reverse ++ [z]) ≠ [E.y] := fun hcon => by
        have h3 := congrArg List.length (h1.p_eq.symm.trans hcon)
        have h4 := List.length_pos_iff.2 hr
        rw [List.length_append, List.length_cons, List.length_singleton] at h3
        omega
      simp only [hBad, BadR]
      rw [← hS]
      simp only [hw, not_true, false_or, h2, or_false])
    (fun w hw _ i hi => by
      obtain ⟨hw, r, a, s, s', hr, h1⟩ := hw
      have hi' := slotsR_subset w hi
      obtain ⟨h2, h3⟩ := mem_slots_ne hi'
      obtain ⟨h4, h5⟩ := later_step h1 hr rfl h2
      rw [word_concat]
      refine ⟨⟨reach_concat.2 ⟨hw, hi⟩, i :: r, a, s, s', by simp, h5 ▸ h4⟩, h5, ?_⟩
      obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hr
      have h6 := h3 v (by rw [h1.q_eq]; rfl)
      rw [h1.q_eq] at h2
      rw [h1.p_eq]
      cases r with
      | nil => exact Env.mem_slots_cons.2 ⟨fun hc => h2 (by simp [hc]), h6⟩
      | cons x r => exact Env.mem_slots_cons.2 ⟨fun hc => h2 (by simp [hc]), h6⟩)
  induction s' with
  | nil =>
    intro k w a s hw hpath hr _
    have h1 : Bad w := by
      refine Or.inr (Or.inr ?_)
      have h2 := hP.good.2
      rw [hpath] at h2
      have h3 : a = E.y := by simpa using h2
      rw [hw, zc_path hpath, h3]
    cases k <;> simp [stopM, h1]
  | cons b s' ih =>
    intro k w a s hw hpath hr hkk
    have hlen : s'.length + 1 ≤ RB d t := by
      have := congrArg List.length hpath
      rw [hP.length_eq] at this
      simp at this
      omega
    have hzc : zc P (w.reverse ++ [z]) = a :: b :: s' := by rw [hw, zc_path hpath]
    have hgood : E.Good (a :: b :: s') := hP.good.suffix ⟨s.reverse, hpath.symm⟩ (by simp)
    have hnb : ¬Bad w := by
      simp only [hBad, BadR, not_or, not_not]
      rw [hzc]
      exact ⟨hr, h.safe hgood (by simp only [List.length_cons]; omega), by simp⟩
    have hA : 0 ≤ 1 / (d : ℝ) ^ s'.length + s'.length * X := by positivity
    cases k with
    | zero =>
      simp only [stopM, hnb, ite_false]
      positivity
    | succ k =>
      simp only [stopM, hnb, ite_false]
      set A := 1 / (d : ℝ) ^ s'.length + s'.length * X with hAdef
      set g : V → ℝ := fun i => (d : ℝ) ^ (RB d t + 1) *
        (1 - E.mass (RB d t + 1 + k) (i :: a :: b :: s')) with hg
      have hg0 : ∀ i, 0 ≤ g i := fun i =>
        mul_nonneg (pow_nonneg hd0.le _) (sub_nonneg.2 (Env.mass_le_one hE _ _))
      have hb : b ∉ E.slots (a :: b :: s') := fun hb => (Env.mem_slots_cons.1 hb).1 rfl
      have h1 : ∀ i ∈ S w, i ∈ insert b (E.slots (a :: b :: s')) ∧
          stopM d S Bad k (w ++ [i]) ≤ if i = b then A else g i := by
        intro i hi
        obtain ⟨h2, h3⟩ := mem_slots_ne (slotsR_subset w hi)
        rw [hw] at h2 h3
        have hr' : Reach S (w ++ [i]) := reach_concat.2 ⟨hr, hi⟩
        by_cases hib : i = b
        · subst hib
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          rw [ite_eq_left rfl]
          exact ih k (w ++ [i]) i (a :: s) (by rw [word_concat, hw])
            (by rw [hpath]; simp) hr' (by omega)
        · have h4 : i ∈ E.slots (a :: b :: s') := Env.mem_slots_cons.2 ⟨hib, h3 a rfl⟩
          refine ⟨Finset.mem_insert_of_mem h4, ?_⟩
          rw [ite_eq_right hib]
          obtain ⟨h5, h6⟩ := leave_step hpath (head_ne_of_tail h2)
            (i := i) (by simpa using fun hc : b = i => hib hc.symm)
          have h7 : zc P ((w ++ [i]).reverse ++ [z]) = i :: a :: b :: s' := by
            rw [word_concat, hw, h6]
          have h8 := hleft k (w ++ [i]) ⟨hr', [i], a, s, b :: s', by simp, by
            rw [h7, word_concat, hw]; exact h5⟩
          rw [h7] at h8
          exact h8
      have h2 : ∑ i ∈ S w, stopM d S Bad k (w ++ [i]) ≤ A + ∑ i ∈ E.slots (a :: b :: s'), g i := by
        calc ∑ i ∈ S w, stopM d S Bad k (w ++ [i]) ≤ ∑ i ∈ S w, if i = b then A else g i :=
              Finset.sum_le_sum fun i hi => (h1 i hi).2
          _ ≤ ∑ i ∈ insert b (E.slots (a :: b :: s')), if i = b then A else g i :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (h1 i hi).1) fun i _ _ => by
                split_ifs
                exacts [hA, hg0 i]
          _ = A + ∑ i ∈ E.slots (a :: b :: s'), g i := by
              rw [Finset.sum_insert hb, ite_eq_left rfl]
              congr 1
              exact Finset.sum_congr rfl fun i hi => ite_eq_right fun hc : i = b => hb (hc ▸ hi)
      have h3 : ∑ i ∈ E.slots (a :: b :: s'), g i ≤ d * X := by
        rw [hg, ← Finset.mul_sum]
        have h4 := sum_slots_le hE (RB d t + 1 + k) hgood
        have h5 := h.counting (n := RB d t + 1 + k + 1) hgood (j := s'.length + 1) (by simp)
          (by omega)
        calc (d : ℝ) ^ (RB d t + 1) *
              ∑ i ∈ E.slots (a :: b :: s'), (1 - E.mass (RB d t + 1 + k) (i :: a :: b :: s'))
            ≤ (d : ℝ) ^ (RB d t + 1) * (d * ((d : ℝ) ^ (s'.length + 1) * (2 * del t ^ 220))) :=
              mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hd0.le))
                (pow_nonneg hd0.le _)
          _ = d * ((d : ℝ) ^ (RB d t + 1 + (s'.length + 1)) * (2 * del t ^ 220)) := by
              rw [pow_add]; ring
          _ ≤ d * X := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by omega)) hε) hd0.le
      rw [div_le_iff₀ hd0]
      refine (h2.trans (add_le_add_right h3 A)).trans ?_
      have h4 : 1 / (d : ℝ) ^ (b :: s').length * d = 1 / (d : ℝ) ^ s'.length := by
        rw [List.length_cons, pow_succ]; field_simp
      have h5 : (s'.length : ℝ) * X ≤ s'.length * X * d :=
        le_mul_of_one_le_right (by positivity) hd1
      rw [add_mul, h4, hAdef, List.length_cons]
      push_cast
      linarith

end Walk

/-- The marginal (8.4) at a candidate. -/
theorem mean_le {C : ℝ} (hT : TreeCmp C) (hC : 0 < C) (hW : WeitzRecursion)
    (h : Regular G d t lam F Q) (ht : 0 < t) (ht' : t ≤ del t ^ 160) (hCδ : 432 * C * del t ^ 2 ≤ 1)
    (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d) (ρ₀ : V → Ord V) {z : V}
    (hz : z ∈ cand G d t F Q) :
    |occ (hc G (freeAct lam (rt t) F)) z - 1 / (d + 1)| ≤ del t ^ 2 / d := by
  obtain ⟨P, hPg, hPl, hPh⟩ := h.mem_cand.1 hz
  have hP : Direct G d t lam F Q P z := ⟨hPg, hPl, hPh⟩
  set E := testEnv G d t lam F Q with hEdef
  set Ez := rootEnv G d t lam F z with hEz
  set ℓ := freeAct lam (rt t) F with hℓdef
  have hr0 : 0 ≤ rt t := by unfold rt del; positivity
  have hfld : fld ℓ (fun _ => 0) = ℓ := by funext v; simp [fld]
  have hh : ∀ v : V, |(fun _ => (0 : ℝ)) v| ≤ rt t / 2 := fun v => by simpa using by linarith
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => by
    rw [← hfld]; exact act_nonneg hl v
  have hℓ' : ∀ v, ℓ v ≤ lamC d := fun v => by
    rw [← hfld]; exact act_le h.two_le ht hl hl' hh v
  have hE : E.OK := h.ok
  have hPs : E.AllSafe 1 P := h.allSafe hPg (by rw [hPl]; omega)
  set S := slotsR Ez z with hS
  set Bad := BadR E Ez (RB d t + 1) P z with hBad
  obtain ⟨-, hk1, -, -⟩ := kB_bounds h.two_le h.del_pos h.del_le h.d_le
  have hd0 : (0 : ℝ) < d := by have := h.two_le; positivity
  have hlast : ∀ w : List V, (w.reverse ++ [z]).getLast? = some Ez.y := fun w => by simp [hEz, rootEnv]
  have hcons : ∀ w : List V, w ≠ [] → ∃ u v q, w.reverse ++ [z] = u :: v :: q := fun w hw => by
    cases hr : w.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) hw
    | cons u q =>
      cases q with
      | nil => exact ⟨u, z, [], rfl⟩
      | cons v q => exact ⟨u, v, q ++ [z], rfl⟩
  have hstop : stopM d S Bad (kB d t) [] ≤
      1 / (d : ℝ) ^ RB d t + RB d t * ((d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220)) := by
    obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil hPg.ne_nil
    obtain rfl : a = z := by simpa using hPh
    have hl : P'.length = RB d t := by simpa using hPl
    have := stop_le h hP (s' := P') (kB d t) [] a [] (by simp) (by simp) reach_nil le_rfl
    rwa [hl] at this
  have hroot0 : 1 / ((d : ℝ) + 1) ≤ 1 / d := one_div_le_one_div_of_le hd0 (by linarith)
  have hroot1 : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
  have key := hT d h.two_le V S ?_ ?_
    (fun w => cut ℓ (Ez.qry ρ₀ (w.reverse ++ [z])).1 (Ez.qry ρ₀ (w.reverse ++ [z])).2)
    (fun _ => lamC d) (fun w => Ez.val ρ₀ ℓ (w.reverse ++ [z]))
    (fun w => if w = [] then 1 / ((d : ℝ) + 1) else 1 / d) Bad (kB d t) (gB t) hk1
    (gB_bounds h.del_pos h.del_le ht ht').1 ?_ ?_ ?_
  · -- from messages to marginals
    have h1 := key.trans (mul_le_mul_of_nonneg_left
      (mean_error h.two_le h.del_pos h.del_le h.d_le ht ht' hstop) hC.le)
    have e1 : Ez.val ρ₀ ℓ (([] : List V).reverse ++ [z]) = occ (hc G ℓ) z := by
      have : cut ℓ (∅ : Finset V) = ℓ := by funext v; simp [cut]
      change occ (hc G (cut ℓ ∅)) z = _
      rw [this]
    simp only [e1, ite_true] at h1
    obtain ⟨h2, h3⟩ := Env.val_mem (E := Ez) (ρ₀ := ρ₀) hW hℓ h.two_le hℓ' (([] : List V).reverse ++ [z])
    rw [e1] at h2 h3
    have h4 := abs_sub_le_msg h.two_le h2 h3 hroot1 (hroot0.trans (inv_d_le_qMax h.two_le))
    refine h4.trans ?_
    calc 36 / (d : ℝ) * |msg d (occ (hc G ℓ) z) - msg d (1 / ((d : ℝ) + 1))|
        ≤ 36 / d * (C * (12 * del t ^ 4)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 432 * C * del t ^ 2 * (del t ^ 2 / d) := by ring
      _ ≤ 1 * (del t ^ 2 / d) :=
          mul_le_mul_of_nonneg_right hCδ (div_nonneg (pow_nonneg h.del_pos.le _) hd0.le)
      _ = del t ^ 2 / d := one_mul _
  · -- slots at the root
    refine (Finset.card_le_card ((slotsR_subset []).trans (Env.slots_subset z []))).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact h.degree_le z
  · intro w hw
    obtain ⟨u, v, q, huv⟩ := hcons w hw
    rw [hS, slotsR, huv]
    split_ifs with hch
    · have h1 : v ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]; exact (List.isChain_cons_cons.1 hch).1
      change ((G.neighborFinset u).erase v).card ≤ d
      rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree]
      have := h.degree_le u
      omega
    · simp
  · intro w
    refine ⟨?_, ?_, (lamC_pos h.two_le).le, le_rfl⟩
    · unfold cut; split_ifs <;> [exact le_rfl; exact hℓ _]
    · unfold cut; split_ifs <;> [exact (lamC_pos h.two_le).le; exact hℓ' _]
  · intro w
    obtain ⟨h1, h2⟩ := Env.val_mem (E := Ez) (ρ₀ := ρ₀) hW hℓ h.two_le hℓ' (w.reverse ++ [z])
    refine ⟨h1, h2, ?_⟩
    split_ifs
    exacts [⟨hroot1, hroot0.trans (inv_d_le_qMax h.two_le)⟩,
      ⟨(inv_d_pos h.two_le).le, inv_d_le_qMax h.two_le⟩]
  · intro w _ hw
    obtain ⟨r, a, s, s', hsp, hsafe⟩ := split_of_word h hP hw
    have hnb := hw w (List.prefix_refl _)
    simp only [hBad, BadR, not_or, not_not] at hnb
    obtain ⟨-, hsw, hny⟩ := hnb
    have hpth : Pth G (fun v => v ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam v) (w.reverse ++ [z]) :=
      split_good (E := E) (n := RB d t) (fun v hv => hv.2) hPg hPs (by rw [hPl]) hsp hsafe
    have hSw : S w = Ez.slots (w.reverse ++ [z]) := by
      rw [hS, slotsR, ite_eq_left (show (w.reverse ++ [z]).IsChain Ez.G.Adj from hpth.chain)]
    obtain ⟨u, q, huq⟩ : ∃ u q, w.reverse ++ [z] = u :: q := List.exists_cons_of_ne_nil (by simp)
    -- all slots are present
    have hdeg : (G.neighborFinset u).card = d + 1 := by
      have hhead := hsp.head
      cases hzc : zc P (w.reverse ++ [z]) with
      | nil => rw [hsp.p_eq] at hzc; simp at hzc
      | cons u' q' =>
        rw [hzc] at hsw hhead hny
        rw [huq] at hhead
        obtain rfl : u = u' := by simpa using hhead
        cases q' with
        | nil =>
          obtain ⟨rfl, -⟩ := Env.good_singleton.1 hsw.good
          exact absurd rfl hny
        | cons v' q' => exact card_nbrs hE hsw
    have hgood : Ez.Good (u :: q) := ⟨huq ▸ hpth, by rw [← huq]; exact hlast w⟩
    have hact : cut ℓ (Ez.qry ρ₀ (w.reverse ++ [z])).1 (Ez.qry ρ₀ (w.reverse ++ [z])).2 = ℓ u := by
      rw [huq]
      exact Env.cut_qry (fun v hv => by simp [hEz, rootEnv] at hv) hgood
    refine ⟨?_, ?_, Or.inr ?_⟩
    · simp only [word_concat, hSw]
      rw [huq]
      exact Env.val_rec hW hℓ hgood.2
    · have hne : ∀ i, ¬(w ++ [i] = []) := fun i => by simp
      simp only [hne, ite_false, hSw]
      split_ifs with hw0
      · subst hw0
        obtain ⟨rfl, rfl⟩ : z = u ∧ [] = q := by simpa using huq
        refine (par_top h.two_le ?_ fun _ _ => rfl).symm
        change ((G.neighborFinset z) \ ∅).card = d + 1
        rw [Finset.sdiff_empty]; exact hdeg
      · refine (par_fixed h.two_le ?_ fun _ _ => rfl).symm
        obtain ⟨u', v, q', huv⟩ := hcons w hw0
        obtain ⟨rfl, rfl⟩ : u = u' ∧ q = v :: q' := by
          rw [huq] at huv; simpa using huv
        rw [huq]
        have h1 : v ∈ G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]; exact (Env.good_cons_iff.1 hgood).2.1
        change ((G.neighborFinset u).erase v).card = d
        rw [Finset.card_erase_of_mem h1, hdeg]; rfl
    · obtain ⟨hu1, hu2⟩ := hgood.1.dom u List.mem_cons_self
      have h5 := act_log h.two_le ht h.del_pos h.del_le hl' hh hu1 hu2
      rw [← hℓdef, hfld] at h5
      simp only [hact]
      exact ⟨h5.1, lamC_pos h.two_le, h5.2⟩

end CriticalMixing.HardCoreUpper.Candidates
