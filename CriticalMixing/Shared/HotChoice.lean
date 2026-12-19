import CriticalMixing.Shared.Harris
import CriticalMixing.Shared.Ranking

/-!
# Choices that prefer hot neighbors

Given a random set `h` of hot vertices, a vertex flips a fair coin. On one side it uses a private
uniform ranking of its slots. On the other side it moves to a uniform hot neighbor, or to a uniform
slot if it has no hot neighbor; the vertex of arrival is always excluded. Averaged over `h`, every
slot of a neighbor still has at least the uniform probability (`mean_unif_cand_ge`), but two vertices
with a common neighbor `w` both move to `w` with probability of order `1 / d`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V]

/-- The uniform law on `B`. -/
def unif (B : Finset V) (t : V) : ℝ := if t ∈ B then 1 / (B.card : ℝ) else 0

omit [Fintype V] in
lemma unif_nonneg (B : Finset V) (t : V) : 0 ≤ unif B t := by
  unfold unif; split_ifs <;> positivity

lemma sum_unif {B : Finset V} (hB : B.Nonempty) : ∑ t, unif B t = 1 := by
  have : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  unfold unif
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The candidates after arrival from `u`: the hot neighbors, or all slots if there are none. -/
def cand (S N : Finset V) (h : V → Bool) (u : V) : Finset V :=
  if hot (N.erase u) h = ∅ then S.erase u else hot (N.erase u) h

/-- The next vertex. The local choice is a pair of top slots or a table of next vertices. -/
def mixNext : (V × V) ⊕ (V → V) → V → V
  | .inl ab => topNext ab
  | .inr r => r

/-- The law of the local choice at a vertex with slots `S` and neighbors `N`. -/
def mixLaw (d : ℕ) (S N : Finset V) (h : V → Bool) : (V × V) ⊕ (V → V) → ℝ
  | .inl ab => 1 / 2 * topLaw d S ab
  | .inr r => 1 / 2 * ∏ u, unif (cand S N h u) (r u)

variable {d : ℕ} {S N : Finset V}

lemma mixLaw_nonneg (h : V → Bool) (a : (V × V) ⊕ (V → V)) : 0 ≤ mixLaw d S N h a := by
  cases a with
  | inl ab => exact mul_nonneg (by norm_num) (topLaw_nonneg ab)
  | inr r => exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => unif_nonneg _ _)

omit [Fintype V] in
lemma cand_nonempty (hd : 2 ≤ d) (hS : S.card = d + 1) (h : V → Bool) (u : V) :
    (cand S N h u).Nonempty := by
  unfold cand
  split_ifs with h0
  · rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := S) (a := u)
    omega
  · exact Finset.ne_empty_iff_nonempty.1 h0

lemma sum_table (hd : 2 ≤ d) (hS : S.card = d + 1) (h : V → Bool) :
    ∑ r : V → V, ∏ u, unif (cand S N h u) (r u) = 1 :=
  sum_prod_eq_one _ fun u => sum_unif (cand_nonempty hd hS h u)

lemma sum_mixLaw (hd : 2 ≤ d) (hS : S.card = d + 1) (h : V → Bool) :
    ∑ a, mixLaw d S N h a = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [mixLaw]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_topLaw hd hS, sum_table hd hS]
  norm_num

/-- With probability `1 / 2` the choice is a private ranking. -/
lemma half_top_le (h : V → Bool) (q : (V → V) → Prop) :
    1 / 2 * ∑ ab, topLaw d S ab * (if q (topNext ab) then 1 else 0) ≤
      ∑ a, mixLaw d S N h a * (if q (mixNext a) then 1 else 0) := by
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right ?_)
  · exact Finset.sum_congr rfl fun ab _ => (mul_assoc _ _ _).symm
  · exact Finset.sum_nonneg fun r _ => mul_nonneg (mixLaw_nonneg h _) (by split_ifs <;> norm_num)

/-- The probability of a given next vertex. -/
lemma mix_step (hd : 2 ≤ d) (hS : S.card = d + 1) (h : V → Bool) (u t : V) :
    ∑ a, mixLaw d S N h a * (if mixNext a u = t then 1 else 0) =
      1 / 2 * (∑ ab, topLaw d S ab * (if topNext ab u = t then 1 else 0)) +
        1 / 2 * unif (cand S N h u) t := by
  rw [Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun ab _ => mul_assoc _ _ _
  · have := sum_prod_indep (fun u => unif (cand S N h u))
      (fun u => sum_unif (cand_nonempty hd hS h u)) id ({u} : Finset V)
      Function.injective_id.injOn (fun _ b => if b = t then (1 : ℝ) else 0)
    simp only [Finset.prod_singleton, id] at this
    rw [show ∑ a, unif (cand S N h u) a * (if a = t then (1 : ℝ) else 0) =
      unif (cand S N h u) t by simp] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

/-! ### The candidate law as a function of the hot set -/

omit [Fintype V] in
lemma unif_cand_eq (hN : N ⊆ S) {u t : V} (ht : t ∈ N.erase u) (h : V → Bool) :
    unif (cand S N h u) t = hotShare (N.erase u) h t +
      1 / ((S.erase u).card : ℝ) * (if hot (N.erase u) h = ∅ then 1 else 0) := by
  have htS : t ∈ S.erase u := Finset.erase_subset_erase u hN ht
  have hmem : t ∈ hot (N.erase u) h ↔ h t = true := by simp only [hot, mem_filter, ht, true_and]
  unfold cand
  split_ifs with h0
  · have : ¬ h t = true := fun e => by rw [h0] at hmem; exact absurd (hmem.2 e) (by simp)
    rw [unif, ite_eq_left htS, hotShare, ite_eq_right this]
    ring
  · rw [unif, hotShare]
    simp only [hmem]
    ring

/-- On average the candidate law gives a neighbor at least the uniform probability. -/
lemma mean_unif_cand_ge (hN : N ⊆ S) {u t : V} (ht : t ∈ N.erase u) :
    1 / ((S.erase u).card : ℝ) ≤
      ∑ h, setLaw (hotLaw d) h * unif (cand S N h u) t := by
  have hsub := Finset.erase_subset_erase u hN
  have hpos : (0 : ℝ) < (S.erase u).card := by
    exact_mod_cast Finset.card_pos.2 ⟨t, hsub ht⟩
  have hle : ((N.erase u).card : ℝ) ≤ (S.erase u).card := by
    exact_mod_cast Finset.card_le_card hsub
  have key := card_mul_mean_hotShare d ht
  set a := ∑ h, setLaw (hotLaw d) h * hotShare (N.erase u) h t with ha
  set b := ∑ h, setLaw (hotLaw (V := V) d) h *
    (if hot (N.erase u) h = ∅ then (1 : ℝ) else 0) with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun h _ =>
    mul_nonneg (setLaw_nonneg (hotLaw_nonneg d) h) (by unfold hotShare; split_ifs <;> positivity)
  have e : ∑ h, setLaw (hotLaw d) h * unif (cand S N h u) t =
      a + 1 / ((S.erase u).card : ℝ) * b := by
    rw [ha, hb, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [unif_cand_eq hN ht]; ring
  rw [e, div_le_iff₀ hpos]
  have : 1 / ((S.erase u).card : ℝ) * b * (S.erase u).card = b := by field_simp
  nlinarith

omit [Fintype V] in
/-- More heat at `t` and less heat elsewhere increase the probability of `t`. -/
lemma unif_cand_mono (hN : N ⊆ S) {u t : V} (ht : t ∈ N.erase u) {h h' : V → Bool}
    (h1 : h t = true → h' t = true)
    (h2 : ∀ v ∈ N.erase u, v ≠ t → h' v = true → h v = true) :
    unif (cand S N h u) t ≤ unif (cand S N h' u) t := by
  have htS : t ∈ S.erase u := Finset.erase_subset_erase u hN ht
  have hK : (1 : ℝ) ≤ (S.erase u).card := by exact_mod_cast Finset.card_pos.2 ⟨t, htS⟩
  have hmem : ∀ k : V → Bool, t ∈ hot (N.erase u) k ↔ k t = true := fun k => by
    simp only [hot, mem_filter, ht, true_and]
  by_cases hh : h t = true
  · have m1 := (hmem h).2 hh
    have m2 := (hmem h').2 (h1 hh)
    have hsub : hot (N.erase u) h' ⊆ hot (N.erase u) h := by
      intro v hv
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨hv, ?_⟩
      by_cases e : v = t
      · rw [e]; exact hh
      · exact h2 v hv e hv'
    rw [cand, ite_eq_right (Finset.ne_empty_of_mem m1), cand, ite_eq_right (Finset.ne_empty_of_mem m2),
      unif, ite_eq_left m1, unif, ite_eq_left m2]
    have hp : (0 : ℝ) < (hot (N.erase u) h').card := by exact_mod_cast Finset.card_pos.2 ⟨t, m2⟩
    exact one_div_le_one_div_of_le hp (by exact_mod_cast Finset.card_le_card hsub)
  · by_cases h0 : hot (N.erase u) h = ∅
    · have hsub : hot (N.erase u) h' ⊆ {t} := by
        intro v hv
        obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
        by_contra e
        have : v ∈ hot (N.erase u) h :=
          Finset.mem_filter.2 ⟨hv, h2 v hv (by simpa using e) hv'⟩
        rw [h0] at this
        simp at this
      have e1 : unif (cand S N h u) t = 1 / ((S.erase u).card : ℝ) := by
        rw [cand, ite_eq_left h0, unif, ite_eq_left htS]
      rw [e1]
      by_cases hh' : h' t = true
      · have m2 := (hmem h').2 hh'
        have e : hot (N.erase u) h' = {t} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 m2)
        rw [cand, ite_eq_right (Finset.ne_empty_of_mem m2), e, unif, ite_eq_left (Finset.mem_singleton_self t),
          Finset.card_singleton]
        exact one_div_le_one_div_of_le (by norm_num) (by simpa using hK)
      · have e : hot (N.erase u) h' = ∅ := by
          rcases Finset.subset_singleton_iff.1 hsub with e | e
          · exact e
          · exact absurd ((hmem h').1 (by rw [e]; simp)) hh'
        rw [cand, ite_eq_left e, unif, ite_eq_left htS]
    · rw [cand, ite_eq_right h0, unif, ite_eq_right fun m => hh ((hmem h).1 m)]
      exact unif_nonneg _ _

omit [Fintype V] in
/-- If `t` is the only hot neighbor, then it is the only candidate. -/
lemma unif_cand_eq_one {u t : V} (ht : t ∈ N.erase u) {h : V → Bool} (h1 : h t = true)
    (h2 : ∀ v ∈ N.erase u, v ≠ t → h v = false) : unif (cand S N h u) t = 1 := by
  have e : hot (N.erase u) h = {t} := by
    ext v
    simp only [hot, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hv'⟩
      by_contra hne
      rw [h2 v hv hne] at hv'
      exact Bool.false_ne_true hv'
    · rintro rfl
      exact ⟨ht, h1⟩
  rw [cand, ite_eq_right (by rw [e]; simp), e, unif]
  simp

end CriticalMixing.Shared
