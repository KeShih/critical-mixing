import CriticalMixing.Shared.Paths
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two walks that share their choices

A choice system `T` sends the current vertex `v` and the previous vertex `u` to the next vertex
`T v u`. The first step from `x` uses `T x x`. Two walks with the same choice system start at `x` and
`z`. A meeting `(p, q)` is a simple path from `x` to `z` made of the first `p` steps of one walk and
the first `q` steps of the other, such that both walks make the same next step from the common vertex.
For any choice system there are at most two meetings (`Meet.not_three`). Averaging over a random
choice system with independent choices at the vertices gives `sum_prob_le_two`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type}

/-- The previous and the current vertex after `n` steps. -/
def walkState (T : V → V → V) (x : V) : ℕ → V × V
  | 0 => (x, x)
  | n + 1 => ((walkState T x n).2, T (walkState T x n).2 (walkState T x n).1)

/-- The vertex after `n` steps. -/
def walk (T : V → V → V) (x : V) (n : ℕ) : V := (walkState T x n).2

@[simp] lemma walk_zero (T : V → V → V) (x : V) : walk T x 0 = x := rfl

lemma walk_succ (T : V → V → V) (x : V) (n : ℕ) :
    walk T x (n + 1) = T (walk T x n) (walk T x (n - 1)) := by
  cases n <;> rfl

/-- The first `p` steps from `x` and the first `q` steps from `z` form a simple path, and both walks
make the same next step. -/
structure Meet (T : V → V → V) (x z : V) (p q : ℕ) : Prop where
  injX : ∀ a ≤ p, ∀ b ≤ p, walk T x a = walk T x b → a = b
  injZ : ∀ a ≤ q, ∀ b ≤ q, walk T z a = walk T z b → a = b
  cross : ∀ a ≤ p, ∀ b ≤ q, walk T x a = walk T z b → a = p ∧ b = q
  eq : walk T x p = walk T z q
  next : walk T x (p + 1) = walk T z (q + 1)

namespace Meet

variable {T : V → V → V} {x z : V} {p q p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}

/-- After a meeting the two walks agree for ever. -/
lemma agree (h : Meet T x z p q) (k : ℕ) :
    walk T x (p + k) = walk T z (q + k) ∧ walk T x (p + k + 1) = walk T z (q + k + 1) := by
  induction k with
  | zero => exact ⟨h.eq, h.next⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [walk_succ, walk_succ]
    simp only [← add_assoc, Nat.add_sub_cancel]
    rw [ih.1, ih.2]

/-- Two meetings occur in opposite orders. -/
lemma lt_of_lt (h₁ : Meet T x z p₁ q₁) (h₂ : Meet T x z p₂ q₂) (h : p₁ < p₂) : q₂ < q₁ := by
  by_contra hq
  have := (h₂.cross p₁ h.le q₁ (by omega) h₁.eq).1
  omega

lemma snd_eq (h₁ : Meet T x z p q₁) (h₂ : Meet T x z p q₂) : q₁ = q₂ := by
  rcases le_total q₁ q₂ with h | h
  · exact (h₂.cross p le_rfl q₁ h h₁.eq).2
  · exact (h₁.cross p le_rfl q₂ h h₂.eq).2.symm

/-- There are no three meetings. -/
lemma not_three (h₁ : Meet T x z p₁ q₁) (h₂ : Meet T x z p₂ q₂) (h₃ : Meet T x z p₃ q₃)
    (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) : False := by
  have hq₁ := h₁.lt_of_lt h₂ h₁₂
  have hq₂ := h₂.lt_of_lt h₃ h₂₃
  by_cases hc : p₃ - p₂ ≤ q₁ - q₂
  · have e := (h₂.agree (p₃ - p₂)).1
    rw [show p₂ + (p₃ - p₂) = p₃ by omega, h₃.eq] at e
    have := h₁.injZ _ (by omega) _ (by omega) e
    omega
  · have e := (h₂.agree (q₁ - q₂)).1
    rw [show q₂ + (q₁ - q₂) = q₁ by omega, ← h₁.eq] at e
    have := h₃.injX _ (by omega) _ (by omega) e
    omega

end Meet

/-- A finite set of meetings has at most two elements. -/
lemma card_meet_le_two (T : V → V → V) (x z : V) (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Meet T x z a.1 a.2) : s.card ≤ 2 := by
  by_contra hc
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.1 (not_le.1 hc)
  have ha := hs _ ha
  have hb := hs _ hb
  have hc := hs _ hc
  simp only at ha hb hc
  have key : ∀ {u u' v v' : ℕ}, Meet T x z u u' → Meet T x z v v' → (u, u') ≠ (v, v') → u ≠ v := by
    rintro u u' v v' hu hv hne rfl
    exact hne (by rw [hu.snd_eq hv])
  have h1 := key ha hb hab
  have h2 := key ha hc hac
  have h3 := key hb hc hbc
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ha.not_three hb hc h1 h3
  · exact ha.not_three hc hb h2 h3
  · omega
  · exact hc.not_three ha hb h2 h1
  · exact hb.not_three ha hc h1 h2
  · omega
  · exact hb.not_three hc ha h3 h2
  · exact hc.not_three hb ha h3 h1

/-! ### Following a path -/

/-- The vertices of a path from `x` to `z`, continued by `z`. -/
def pathFun (z : V) (l : List V) (i : ℕ) : V := l.getD i z

/-- The requirement on the choice `t` at the `i`-th vertex of the path `c`, when the meeting vertex
has index `p`: move along the path towards index `p`, and at `p` ignore the arm of arrival. -/
def Loc (c : ℕ → V) (p i : ℕ) (t : V → V) : Prop :=
  if i < p then t (c (i - 1)) = c (i + 1)
  else if i = p then t (c (p - 1)) = t (c (p + 1)) else t (c (i + 1)) = c (i - 1)

section Follow

variable {T : V → V → V} {c : ℕ → V} {x z : V} {j p : ℕ}

lemma walk_left (hx : c 0 = x) (h : ∀ i ≤ j, Loc c p i (T (c i))) (hp : p ≤ j) :
    ∀ i ≤ p, walk T x i = c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    cases i with
    | zero => exact hx.symm
    | succ i =>
      have h1 := h i (by omega)
      rw [Loc, ite_eq_left (by omega)] at h1
      rw [walk_succ, ih i (by omega) (by omega), ih (i - 1) (by omega) (by omega), h1]

lemma walk_right (hz : c j = z) (hz' : c (j + 1) = z) (h : ∀ i ≤ j, Loc c p i (T (c i)))
    (hp : p ≤ j) : ∀ i ≤ j - p, walk T z i = c (j - i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    cases i with
    | zero => exact hz.symm
    | succ i =>
      have h1 := h (j - i) (by omega)
      rw [Loc, ite_eq_right (by omega), ite_eq_right (by omega)] at h1
      have h2 : walk T z (i - 1) = c (j - i + 1) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi'
        · simp [hz']
        · rw [ih (i - 1) (by omega) (by omega)]
          congr 1; omega
      rw [walk_succ, ih i (by omega) (by omega), h2, h1]
      congr 1

lemma meet_of_loc (hx : c 0 = x) (hz : c j = z) (hz' : c (j + 1) = z)
    (hc : ∀ a ≤ j, ∀ b ≤ j, c a = c b → a = b) (hp : 1 ≤ p) (hpj : p < j)
    (h : ∀ i ≤ j, Loc c p i (T (c i))) : Meet T x z p (j - p) := by
  have hX := walk_left hx h hpj.le
  have hZ := walk_right hz hz' h hpj.le
  refine ⟨fun a ha b hb e => ?_, fun a ha b hb e => ?_, fun a ha b hb e => ?_, ?_, ?_⟩
  · rw [hX a ha, hX b hb] at e
    exact hc _ (by omega) _ (by omega) e
  · rw [hZ a ha, hZ b hb] at e
    have := hc _ (by omega) _ (by omega) e
    omega
  · rw [hX a ha, hZ b hb] at e
    have := hc _ (by omega) _ (by omega) e
    omega
  · rw [hX p le_rfl, hZ _ le_rfl]
    congr 1; omega
  · have h1 := h p hpj.le
    rw [Loc, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h1
    rw [walk_succ, walk_succ, hX p le_rfl, hX _ (by omega), hZ _ le_rfl, hZ _ (by omega),
      show j - (j - p) = p by omega, show j - (j - p - 1) = p + 1 by omega, h1]

end Follow

/-- The lists that a path bound is taken over. -/
structure Joins (x z : V) (l : List V) : Prop where
  nodup : l.Nodup
  head : l.head? = some x
  last : l.getLast? = some z

namespace Joins

variable {x z : V} {l : List V}

lemma length_pos (h : Joins x z l) : 0 < l.length := by
  have := h.head
  cases l with
  | nil => simp at this
  | cons => simp

lemma pathFun_eq (z : V) (l : List V) {i : ℕ} (hi : i < l.length) : pathFun z l i = l[i] := by
  simp [pathFun, List.getD, hi]

lemma zero (h : Joins x z l) : pathFun z l 0 = x := by
  have := h.head
  rw [List.head?_eq_getElem?] at this
  simp [pathFun, List.getD, this]

lemma end_eq (h : Joins x z l) : pathFun z l (l.length - 1) = z := by
  have := h.last
  rw [List.getLast?_eq_getElem?] at this
  simp [pathFun, List.getD, this]

lemma beyond (z : V) (l : List V) {i : ℕ} (hi : l.length ≤ i) : pathFun z l i = z := by
  simp [pathFun, List.getD, List.getElem?_eq_none hi]

lemma inj (h : Joins x z l) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (e : pathFun z l a = pathFun z l b) : a = b := by
  rw [pathFun_eq z l ha, pathFun_eq z l hb] at e
  exact (h.nodup.getElem_inj_iff).1 e

end Joins

end CriticalMixing.Shared
