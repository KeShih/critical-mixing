import CriticalMixing.Ising.Upper.Influence.Side

/-!
# Repeated copies of a pin

A short route to a pin fixes its copy in the recursion tree. Any other route
to that pin must pass through a node with a missing child nearby. This allows
the signs of distinct copies to differ on a graph with odd cycles.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d L : ℕ}

/-- If the second route has only clean nodes, it agrees with the short one.
At the last disagreement one can walk back along the first route. -/
theorem copy_unique (hG : ∀ v, G.degree v ≤ d + 1) {x : List V} (hx : x ≠ []) (w : List V)
    (hw : w.length ≤ L) (hn : IsNode G (w ++ x)) {y : List V} (hy : IsNode G y)
    (hxy : x <:+ y) (hc : ∀ v, x <:+ v → v <:+ y → Clean d G L v)
    (hh : (w ++ x).head? = y.head?) : w ++ x = y := by
  induction w generalizing y with
  | nil => exact eq_of_suffix_head hy.1 hxy hx hh
  | cons z w ih =>
    have hz : z ∉ w ++ x := (List.nodup_cons.1 hn.1).1
    obtain ⟨p, s, hps⟩ : ∃ p s, w ++ x = p :: s :=
      List.exists_cons_of_ne_nil (by simp [hx])
    obtain ⟨t, rfl⟩ : ∃ t, y = z :: t := by
      cases y with
      | nil => simp at hh
      | cons a t => simp at hh; exact ⟨t, by rw [hh]⟩
    have hxt : x <:+ t := by
      rcases List.suffix_cons_iff.1 hxy with h | h
      · exact absurd (by rw [h]; simp) hz
      · exact h
    obtain ⟨p', t, rfl⟩ : ∃ p' t', t = p' :: t' :=
      List.exists_cons_of_ne_nil fun h => hx (List.suffix_nil.1 (h ▸ hxt))
    rw [List.length_cons] at hw
    by_cases hpp : p = p'
    · subst p'
      have h1 := hn.of_suffix (List.suffix_cons z (w ++ x)) (by rw [hps]; simp)
      have h2 := hy.of_suffix (List.suffix_cons z (p :: t)) (by simp)
      have he := ih (by omega) h1 h2 hxt
        (fun v h1' h2' => hc v h1' (h2'.trans (List.suffix_cons z _))) (by rw [hps]; rfl)
      rw [List.cons_append, he]
    · exfalso
      obtain ⟨v, s', hv⟩ : ∃ v s', x = v :: s' := List.exists_cons_of_ne_nil hx
      have e : z :: w ++ x = (z :: (w ++ [v])) ++ s' := by rw [hv]; simp
      have hpref : (z :: (w ++ [v])) <+: z :: w ++ x := ⟨s', e.symm⟩
      have hhead : (w ++ [v]).head? ≠ some p' := by
        have : (w ++ [v]).head? = (w ++ x).head? := by rw [hv]; cases w <;> simp
        rw [this, hps]
        simpa using hpp
      have h := walk_back hG L z p' t (w ++ [v]) hy (hc _ hxy (List.suffix_refl _))
        (hn.1.sublist hpref.sublist) (hn.2.1.prefix hpref) (by simpa using hw) hhead v (by simp)
      refine h (List.mem_cons_of_mem _ (hxt.subset ?_))
      rw [hv]; simp

/-- All copies reached through clean nodes have the designated positive sign. -/
def PositiveOnClean (G : SimpleGraph V) (d L : ℕ) (z : V) (sg : List V → Bool) (x : List V) : Prop :=
  ∀ t, x <:+ z :: t → IsNode G (z :: t) →
    (∀ v, x <:+ v → v <:+ z :: t → Clean d G L v) → sg (z :: t) = true

theorem positiveOnClean_of_desc (hG : ∀ v, G.degree v ≤ d + 1)
    {x t : List V} {z : V} {sg : List V → Bool} (hx : IsNode G x)
    (hy : z :: t ∈ desc G L x) (hp : sg (z :: t) = true) :
    PositiveOnClean G d L z sg x := by
  obtain ⟨hn, ⟨w, hw⟩, hl⟩ := (mem_desc hx).1 hy
  intro t' hxy hy' hc
  have hlen : w.length ≤ L := by rw [← hw, List.length_append] at hl; omega
  have h := copy_unique hG hx.2.2 w hlen (by rwa [hw]) hy' hxy hc (by rw [hw]; rfl)
  rwa [← h, hw]

theorem PositiveOnClean.cons {x : List V} {y z : V} {sg : List V → Bool}
    (hp : PositiveOnClean G d L z sg x) (hc : Clean d G L x) :
    PositiveOnClean G d L z sg (y :: x) := by
  intro t hxy hy hclean
  refine hp t ((List.suffix_cons y x).trans hxy) hy ?_
  intro v hx hv
  rcases List.suffix_or_suffix_of_suffix hv hxy with h | h
  · rcases List.suffix_cons_iff.1 h with h | h
    · exact hclean v (by rw [h]) hv
    · rwa [← hx.eq_of_length_le h.length_le]
  · exact hclean v h hv

end CriticalMixing.IsingUpper.Influence
