import CriticalMixing.HardCore.Upper.Candidates.Compare

/-!
# Reversing the direct path

`P` is the direct stack from the label `y` to the candidate `z`. A walk from `z` is a stack `q` with `z`
at the bottom. `zc P q` is the stack from `y` attached to it: a step back along `P` removes the head, any
other step is pushed. `Split` describes the pair, where `r` is the part after leaving the direct path.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The stack from the label attached to a walk from the candidate. -/
def zc (P : List V) : List V → List V
  | [] => P
  | [_] => P
  | u :: v :: q => if (zc P (v :: q)).tail.head? = some u then (zc P (v :: q)).tail
      else u :: zc P (v :: q)

/-- The decomposition of a walk from the candidate at the vertex `a` where it leaves the path. -/
structure Split (P q p r : List V) (a : V) (s t : List V) : Prop where
  q_eq : q = r ++ a :: s
  p_eq : p = r ++ a :: t
  path : P = s.reverse ++ a :: t
  leave : ∀ u, [u] <:+ r → ¬u :: a :: t <:+ P

variable {P q p r s t : List V} {a : V}

theorem Split.head (h : Split P q p r a s t) : q.head? = p.head? := by
  rw [h.q_eq, h.p_eq]; cases r <;> rfl

theorem zc_cons (P : List V) (i : V) {q : List V} (hq : q ≠ []) :
    zc P (i :: q) = if (zc P q).tail.head? = some i then (zc P q).tail else i :: zc P q := by
  obtain ⟨v, q, rfl⟩ := List.exists_cons_of_ne_nil hq
  rfl

/-- On the direct path. -/
theorem zc_path : ∀ {s : List V} {a : V} {t : List V}, P = s.reverse ++ a :: t →
    zc P (a :: s) = a :: t
  | [], a, t, h => by simpa [zc] using h
  | c :: s, a, t, h => by
    have h' : P = s.reverse ++ c :: a :: t := by rw [h]; simp
    rw [zc_cons P a (by simp), zc_path h']
    simp

theorem split_path (h : P = s.reverse ++ a :: t) : Split P (a :: s) (a :: t) [] a s t :=
  ⟨rfl, rfl, h, fun u hu => by have := hu.length_le; simp at this⟩

/-- The step that leaves the direct path. -/
theorem leave_step (h : P = s.reverse ++ a :: t) {i : V} (hs : s.head? ≠ some i)
    (ht : t.head? ≠ some i) :
    Split P (i :: a :: s) (i :: a :: t) [i] a s t ∧ zc P (i :: a :: s) = i :: a :: t := by
  refine ⟨⟨rfl, rfl, h, fun u hu hcon => ?_⟩, ?_⟩
  · obtain rfl : u = i := by
      have := hu.eq_of_length rfl
      simpa using this
    cases s with
    | nil =>
      have h1 := hcon.length_le
      rw [h] at h1
      simp at h1
    | cons c s =>
      have h1 : c :: a :: t <:+ P := by rw [h]; exact ⟨s.reverse, by simp⟩
      have h2 := (List.suffix_of_suffix_length_le hcon h1 (by simp)).eq_of_length (by simp)
      exact hs (by rw [(List.cons.inj h2).1]; rfl)
  · rw [zc_cons P i (by simp), zc_path h]
    simp [ht]

/-- A step after leaving the direct path. -/
theorem later_step (h : Split P q p r a s t) (hr : r ≠ []) (hzc : zc P q = p) {i : V}
    (hi : q.tail.head? ≠ some i) :
    Split P (i :: q) (i :: p) (i :: r) a s t ∧ zc P (i :: q) = i :: p := by
  obtain ⟨v, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  refine ⟨⟨by rw [h.q_eq]; rfl, by rw [h.p_eq]; rfl, h.path, fun u hu => h.leave u ?_⟩, ?_⟩
  · rcases List.suffix_cons_iff.1 hu with h1 | h1
    · simp at h1
    · exact h1
  · rw [zc_cons P i (by rw [h.q_eq]; simp), hzc, ite_eq_right]
    rw [h.q_eq] at hi
    rw [h.p_eq]
    cases r <;> simpa using hi

section Good

variable {E : Env V} {n : ℕ}

/-- After leaving the path, an unforced walk neither meets the omitted part nor touches it. -/
theorem omitted (hP : E.Good P) (hPs : E.AllSafe 1 P) (hPl : P.length ≤ n + 1)
    (h : Split P q p r a s t) (hr : r ≠ []) (hp : E.AllSafe (n + 1) p) {u : V}
    (hu : p.head? = some u) {c : V} (hc : c ∈ s) : u ≠ c ∧ ¬E.G.Adj u c := by
  have hpg : E.Good p := (hp p (List.suffix_refl _) (by rw [h.p_eq]; simp)).good
  -- the walk does not contain a longer piece of the direct path
  have key : ∀ y : List V, y <:+ P → y <:+ p → (a :: t).length + 1 ≤ y.length → False := by
    intro y hy hyp hl
    obtain ⟨r', w, rfl⟩ : ∃ r' w, r = r' ++ [w] :=
      ⟨r.dropLast, r.getLast hr, (List.dropLast_append_getLast hr).symm⟩
    have h1 : w :: a :: t <:+ p := by rw [h.p_eq]; exact ⟨r', by simp⟩
    exact h.leave w ⟨r', rfl⟩ ((List.suffix_of_suffix_length_le h1 hyp (by simpa using hl)).trans hy)
  have direct : ∀ c ∈ s, ∃ m, a :: t <:+ m ∧ m ≠ [] ∧ c :: m <:+ P ∧
      ∀ e, m.head? = some e → e = a ∨ e ∈ s := by
    intro c hc
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hc
    refine ⟨s1.reverse ++ a :: t, ⟨_, rfl⟩, by simp, ⟨s2.reverse, by rw [h.path]; simp⟩, ?_⟩
    intro e he
    cases hs1 : s1.reverse with
    | nil => rw [hs1] at he; left; simpa using he.symm
    | cons b s3 =>
      rw [hs1] at he
      obtain rfl : b = e := by simpa using he
      right
      have : b ∈ s1 := by rw [← List.mem_reverse, hs1]; exact List.mem_cons_self
      exact List.mem_append_left _ this
  have first : ∀ c ∈ s, u ≠ c := by
    rintro c hc rfl
    obtain ⟨m, h1, h2, h3, -⟩ := direct u hc
    have hg := hP.suffix h3 (by simp)
    have h4 := h3.length_le
    have h5 := h1.length_le
    have e := hp.unique hg (by omega) (by rw [hu]; rfl)
    exact key _ h3 (by rw [e]) (by rw [List.length_cons (a := u)]; omega)
  refine ⟨first c hc, fun hadj => ?_⟩
  obtain ⟨m, h1, h2, h3, h4⟩ := direct c hc
  have hg := hP.suffix h3 (by simp)
  obtain ⟨e, m, rfl⟩ := List.exists_cons_of_ne_nil h2
  have h5 := h3.length_le
  have h6 := h1.length_le
  have hue : u ≠ e := by
    rintro rfl
    rcases h4 u rfl with rfl | h7
    · -- `u = a` is still on the stack `p`
      obtain ⟨v, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      rw [h.p_eq] at hu hpg
      obtain rfl : v = u := by simpa using hu
      have := hpg.1.nodup
      simp at this
    · exact first u h7 rfl
  have hsafe : E.Good (u :: c :: e :: m) :=
    (hPs _ h3 (by simp)).2.2 u (Env.mem_slots_cons.2 ⟨hue, hadj.symm⟩)
  have e1 := hp.unique hsafe (by rw [List.length_cons (a := u)]; omega) (by rw [hu]; rfl)
  exact key _ h3 (by rw [e1]; exact List.suffix_cons _ _)
    (by rw [List.length_cons (a := c)]; omega)

/-- Without a forced failure, the walk from the candidate is an induced simple path. -/
theorem split_good {D' : V → Prop} (hD : ∀ w, E.D w → D' w) (hP : E.Good P)
    (hPs : E.AllSafe 1 P) (hPl : P.length ≤ n + 1) (h : Split P q p r a s t)
    (hp : E.AllSafe (n + 1) p) : Pth E.G D' q := by
  induction r generalizing q p with
  | nil =>
    have h1 : Pth E.G E.D P.reverse := hP.1.reverse
    rw [h.path] at h1
    rw [h.q_eq]
    exact (h1.suffix ⟨t.reverse, by simp⟩).mono hD
  | cons u r ih =>
    have hq := h.q_eq
    have hp' := h.p_eq
    have h' : Split P (r ++ a :: s) (r ++ a :: t) r a s t :=
      ⟨rfl, rfl, h.path, fun w hw => h.leave w (hw.trans (List.suffix_cons _ _))⟩
    have hs : r ++ a :: t <:+ p := by rw [hp']; exact List.suffix_cons _ _
    have h1 := ih h' (hp.suffix hs)
    have hpg : E.Good p := (hp p (List.suffix_refl _) (by rw [hp']; simp)).good
    have hu : p.head? = some u := by rw [hp']; rfl
    have h2 : ∀ c ∈ s, u ≠ c ∧ ¬E.G.Adj u c := fun c hc =>
      omitted hP hPs hPl h (by simp) hp hu hc
    rw [hp'] at hpg
    rw [hq]
    cases r with
    | nil =>
      obtain ⟨-, g2, g3, -, g5⟩ := Env.good_cons_iff.1 hpg
      refine pth_cons_cons.2 ⟨h1, g2, ?_, fun c hc => (h2 c hc).2, hD u g5⟩
      rw [List.mem_cons, not_or]
      exact ⟨fun h3 => g3 (h3 ▸ List.mem_cons_self), fun hc => (h2 u hc).1 rfl⟩
    | cons v r =>
      change E.Good (u :: v :: (r ++ a :: t)) at hpg
      change Pth E.G D' (u :: v :: (r ++ a :: s))
      obtain ⟨-, g2, g3, g4, g5⟩ := Env.good_cons_iff.1 hpg
      refine pth_cons_cons.2 ⟨h1, g2, ?_, ?_, hD u g5⟩
      · intro hmem
        simp only [List.mem_cons, List.mem_append, not_or] at hmem g3
        rcases hmem with h3 | h3 | h3 | h3
        exacts [g3.1 h3, g3.2.1 h3, g3.2.2.1 h3, (h2 u h3).1 rfl]
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with h3 | h3 | h3
        · exact g4 c (by simp [h3])
        · exact g4 c (by simp [h3])
        · exact (h2 c h3).2

/-- All slots are present at a stack without forced failure that has left the label. -/
theorem card_nbrs (hE : E.OK) {u v : V} {p : List V} (hp : E.Safe (n + 1) (u :: v :: p)) :
    (E.G.neighborFinset u).card = E.d + 1 := by
  have h1 := hp.2.1
  have h2 := (Env.good_cons_iff.1 hp.good).2.1
  have h3 : v ∈ E.G.neighborFinset u := by simpa using h2
  rw [Env.slots, Finset.card_erase_of_mem h3] at h1
  have := hE.two_le
  omega

end Good

end CriticalMixing.HardCoreUpper.Candidates
