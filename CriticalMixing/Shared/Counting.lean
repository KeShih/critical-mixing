import CriticalMixing.Shared.Paths
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Counting simple paths

* `pathWeight_comm`: the path weight is symmetric.
* `sum_pathWeight_level_le`: the paths with exactly `j ≥ 1` edges from `x` have total weight at most
  `(d + 1) / d`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

lemma mem_simplePaths {x z : V} {j : ℕ} {l : List V} :
    l ∈ simplePaths G x z j ↔
      l.Nodup ∧ l.IsChain G.Adj ∧ l.head? = some x ∧ l.getLast? = some z ∧ l.length = j + 1 := by
  simp [simplePaths]

lemma reverse_mem_simplePaths {x z : V} {j : ℕ} {l : List V} (h : l ∈ simplePaths G x z j) :
    l.reverse ∈ simplePaths G z x j := by
  rw [mem_simplePaths] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨List.nodup_reverse.2 h1, ?_, by rw [List.head?_reverse, h4],
    by rw [List.getLast?_reverse, h3], by rw [List.length_reverse, h5]⟩
  rw [List.isChain_reverse]
  exact h2.imp fun a b hab => SimpleGraph.Adj.symm hab

lemma card_simplePaths_comm (G : SimpleGraph V) (x z : V) (j : ℕ) :
    (simplePaths G x z j).card = (simplePaths G z x j).card :=
  Finset.card_nbij' List.reverse List.reverse
    (fun _ h => reverse_mem_simplePaths h) (fun _ h => reverse_mem_simplePaths h)
    (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)

/-- The path weight is symmetric. -/
theorem pathWeight_comm (G : SimpleGraph V) (d N : ℕ) (x z : V) :
    pathWeight G d N x z = pathWeight G d N z x := by
  unfold pathWeight
  exact Finset.sum_congr rfl fun j _ => by rw [card_simplePaths_comm]

lemma pathWeight_nonneg (G : SimpleGraph V) (d N : ℕ) (x z : V) : 0 ≤ pathWeight G d N x z :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma simplePaths_eq_empty {x z : V} {j : ℕ} (h : Fintype.card V ≤ j) :
    simplePaths G x z j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨h1, -, -, -, h5⟩ := mem_simplePaths.1 hl
  have := h1.length_le_card
  omega

lemma simplePaths_zero_subset (x z : V) :
    simplePaths G x z 0 ⊆ if x = z then {[x]} else ∅ := by
  intro l hl
  obtain ⟨-, -, h3, h4, h5⟩ := mem_simplePaths.1 hl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h5
  simp at h3 h4
  subst h3; subst h4
  simp

lemma card_simplePaths_zero_le (x z : V) :
    (simplePaths G x z 0).card ≤ if x = z then 1 else 0 := by
  refine (Finset.card_le_card (simplePaths_zero_subset x z)).trans ?_
  split_ifs <;> simp

/-- All simple paths with `j` edges that end at `z`. -/
def pathsTo (G : SimpleGraph V) (z : V) (j : ℕ) : Finset (List V) :=
  univ.biUnion fun x => simplePaths G x z j

lemma mem_pathsTo {z : V} {j : ℕ} {l : List V} :
    l ∈ pathsTo G z j ↔ l.Nodup ∧ l.IsChain G.Adj ∧ l.getLast? = some z ∧ l.length = j + 1 := by
  simp only [pathsTo, mem_biUnion, mem_univ, true_and, mem_simplePaths]
  constructor
  · rintro ⟨x, h1, h2, -, h4, h5⟩
    exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩
    cases l with
    | nil => simp at h5
    | cons a l => exact ⟨a, h1, h2, rfl, h4, h5⟩

lemma card_pathsTo (G : SimpleGraph V) (z : V) (j : ℕ) :
    (pathsTo G z j).card = ∑ x, (simplePaths G x z j).card := by
  refine Finset.card_biUnion fun x _ y _ hxy => ?_
  refine Finset.disjoint_left.2 fun l h1 h2 => ?_
  have e1 := (mem_simplePaths.1 h1).2.2.1
  have e2 := (mem_simplePaths.1 h2).2.2.1
  exact hxy (Option.some_injective _ (e1.symm.trans e2))

lemma tail_mem_pathsTo {z : V} {j : ℕ} {l : List V} (h : l ∈ pathsTo G z (j + 1)) :
    l.tail ∈ pathsTo G z j := by
  rw [mem_pathsTo] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  match l, h1, h2, h3, h4 with
  | a :: b :: l, h1, h2, h3, h4 =>
    exact ⟨(List.nodup_cons.1 h1).2, h2.tail, by simpa using h3, by simpa using h4⟩

lemma card_pathsTo_zero (z : V) : (pathsTo G z 0).card ≤ 1 := by
  rw [card_pathsTo]
  refine (Finset.sum_le_sum fun x _ => card_simplePaths_zero_le x z).trans ?_
  simp

lemma card_pathsTo_one (hG : ∀ v, G.degree v ≤ d + 1) (z : V) : (pathsTo G z 1).card ≤ d + 1 := by
  have h := Finset.card_le_mul_card_image_of_maps_to (s := pathsTo G z 1) (t := pathsTo G z 0)
    (f := List.tail) (fun _ h => tail_mem_pathsTo h) (d + 1) ?_
  · exact h.trans ((Nat.mul_le_mul_left _ (card_pathsTo_zero z)).trans (by simp))
  intro b hb
  obtain ⟨-, -, -, hlen⟩ := mem_pathsTo.1 hb
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
  refine (Finset.card_le_card (t := (G.neighborFinset v).image fun u => u :: [v]) ?_).trans
    (Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree v).le.trans (hG v)))
  intro l hl
  obtain ⟨hl, ht⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, h2, -, h4⟩ := mem_pathsTo.1 hl
  cases l with
  | nil => simp at h4
  | cons u l =>
    simp only [List.tail_cons] at ht
    subst ht
    simp only [mem_image, SimpleGraph.mem_neighborFinset]
    exact ⟨u, (List.isChain_cons_cons.1 h2).1.symm, rfl⟩

lemma card_pathsTo_succ (hG : ∀ v, G.degree v ≤ d + 1) (z : V) (j : ℕ) :
    (pathsTo G z (j + 2)).card ≤ d * (pathsTo G z (j + 1)).card := by
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := List.tail) (fun _ h => tail_mem_pathsTo h) d ?_
  intro b hb
  obtain ⟨-, hc, -, hlen⟩ := mem_pathsTo.1 hb
  match b, hc, hlen with
  | v :: w :: t, hc, hlen =>
    have hvw : G.Adj v w := (List.isChain_cons_cons.1 hc).1
    refine (Finset.card_le_card
      (t := ((G.neighborFinset v).erase w).image fun u => u :: v :: w :: t) ?_).trans
      (Finset.card_image_le.trans ?_)
    · intro l hl
      obtain ⟨hl, ht⟩ := Finset.mem_filter.1 hl
      obtain ⟨h1, h2, -, h4⟩ := mem_pathsTo.1 hl
      cases l with
      | nil => simp at h4
      | cons u l =>
        simp only [List.tail_cons] at ht
        subst ht
        simp only [mem_image, mem_erase, SimpleGraph.mem_neighborFinset]
        refine ⟨u, ⟨?_, (List.isChain_cons_cons.1 h2).1.symm⟩, rfl⟩
        rintro rfl
        simp at h1
    · rw [Finset.card_erase_of_mem (by simpa using hvw), G.card_neighborFinset_eq_degree]
      have := hG v
      omega

lemma card_pathsTo_le (hG : ∀ v, G.degree v ≤ d + 1) (z : V) (j : ℕ) :
    (pathsTo G z (j + 1)).card ≤ (d + 1) * d ^ j := by
  induction j with
  | zero => simpa using card_pathsTo_one hG z
  | succ j ih =>
    refine (card_pathsTo_succ hG z j).trans ((Nat.mul_le_mul_left d ih).trans (le_of_eq ?_))
    rw [pow_succ]; ring

/-- The simple paths with exactly `j ≥ 1` edges from `x` have total weight at most `(d + 1) / d`. -/
theorem sum_pathWeight_level_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (x : V) {j : ℕ}
    (hj : 1 ≤ j) : ∑ z, ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j ≤ ((d : ℝ) + 1) / d := by
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (∑ z, ((simplePaths G x z (j + 1)).card : ℝ)) ≤ (d + 1) * (d : ℝ) ^ j := by
    have := card_pathsTo_le hG x j
    rw [card_pathsTo] at this
    simp only [card_simplePaths_comm G _ x] at this
    exact_mod_cast this
  rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hd', pow_succ]
  nlinarith

/-- The single path without edges. -/
lemma sum_pathWeight_zero_le (G : SimpleGraph V) (x : V) :
    ∑ z, ((simplePaths G x z 0).card : ℝ) ≤ 1 := by
  have := card_pathsTo_zero (G := G) x
  rw [card_pathsTo] at this
  simp only [card_simplePaths_comm G _ x] at this
  exact_mod_cast this

end CriticalMixing.Shared
