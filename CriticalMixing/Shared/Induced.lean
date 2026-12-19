import CriticalMixing.Shared.HotChoice
import CriticalMixing.Shared.Moment
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The first moment of the length of induced paths

`inducedPathMoment` is the second bound of Lemma 4.3 of the hard-core paper. The paper uses continuous
priorities of the vertices. Here a random set of hot vertices plays their role, with the choices of
`HotChoice.lean`. On an induced path, all steps have monotone probabilities in the same twisted order:
increasing in the heat on the path and decreasing in the heat off the path. Harris' inequality
replaces the independent copies of the paper.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- No edge joins two nonconsecutive vertices of the path `c`. -/
def NoChord (G : SimpleGraph V) (c : ℕ → V) (j : ℕ) : Prop :=
  ∀ a b, b ≤ j → a + 1 < b → ¬ G.Adj (c a) (c b)

omit [Fintype V] in
/-- A neighbor on the path, other than the vertex of arrival, is the target. -/
lemma NoChord.eq_tgt {c : ℕ → V} {j p i k : ℕ} (hc : NoChord G c j) (hi : i ≤ j) (hip : i ≠ p)
    (hk : k ≤ j) (hadj : G.Adj (c i) (c k)) (hne : c k ≠ arr c p i) : c k = tgt c p i := by
  have hki : k ≠ i := by rintro rfl; exact G.loopless.irrefl _ hadj
  have h1 : ¬ i + 1 < k := fun h => hc i k hk h hadj
  have h2 : ¬ k + 1 < i := fun h => hc k i hi h hadj.symm
  rcases (by omega : k = i + 1 ∨ k = i - 1) with rfl | rfl
  · unfold arr at hne
    unfold tgt
    split_ifs at hne ⊢ with hlt
    · rfl
    · exact absurd rfl hne
  · unfold arr at hne
    unfold tgt
    split_ifs at hne ⊢ with hlt
    · exact absurd rfl hne
    · rfl

/-- The probability that the choice at index `i` follows the path, for a fixed hot set. -/
def stepProb (G : SimpleGraph V) (d : ℕ) (S : V → Finset V) (c : ℕ → V) (p i : ℕ) (h : V → Bool) : ℝ :=
  ∑ a, mixLaw d (S (c i)) (G.neighborFinset (c i)) h a * if Loc c p i (mixNext a) then 1 else 0

/-- The probability of the target at index `i` under the hot choice. -/
def hotProb (G : SimpleGraph V) (S : V → Finset V) (c : ℕ → V) (p i : ℕ) (h : V → Bool) : ℝ :=
  unif (cand (S (c i)) (G.neighborFinset (c i)) h (arr c p i)) (tgt c p i)

/-- The neighbors off the path of the two predecessors of the meeting vertex. -/
def rivals (G : SimpleGraph V) (c : ℕ → V) (j p : ℕ) : Finset V :=
  (G.neighborFinset (c (p - 1)) ∪ G.neighborFinset (c (p + 1))).filter fun v => ∀ k ≤ j, c k ≠ v

/-- The lower bounds for the steps. The one at `p` accounts for the indices `p - 1`, `p`, `p + 1`. -/
def lowBound (G : SimpleGraph V) (d : ℕ) (S : V → Finset V) (c : ℕ → V) (j p i : ℕ)
    (h : V → Bool) : ℝ :=
  if i = p then 1 / 24 * (if h (c p) = true ∧ ∀ v ∈ rivals G c j p, h v = false then 1 else 0)
  else 1 / 2 * (1 / (d : ℝ) * endLoss j i) + 1 / 2 * hotProb G S c p i h

/-- The indices at which the lower bounds are multiplied. -/
def restIdx (j p : ℕ) : Finset ℕ := ((range (j + 1)).erase (p - 1)).erase (p + 1)

section Steps

variable {S : V → Finset V} (hS : ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1)
  {c : ℕ → V} {j p i : ℕ}

include hS

omit hS in
lemma tgt_mem (hc : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) (hi : i ≤ j) (hip : i ≠ p) :
    tgt c p i ∈ (G.neighborFinset (c i)).erase (arr c p i) := by
  refine Finset.mem_erase.2 ⟨?_, by simpa using hc.adj_tgt hp hpj hi hip⟩
  by_cases he : i = 0 ∨ i = j
  · rw [hc.arr_end hp hpj he]
    exact (hc.adj_tgt hp hpj hi hip).ne'
  · push Not at he
    exact (hc.arr_ne_tgt hpj hi hip he.1 he.2).symm

lemma stepProb_ge (hd : 2 ≤ d) (hc : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) (hi : i ≤ j)
    (hip : i ≠ p) (h : V → Bool) :
    1 / 2 * (1 / (d : ℝ) * endLoss j i) + 1 / 2 * hotProb G S c p i h ≤ stepProb G d S c p i h := by
  have h1 := topLaw_loc hd hS hc hp hpj hi hip
  unfold stepProb hotProb
  simp only [loc_iff hip] at h1 ⊢
  rw [mix_step hd (hS _).2.2]
  linarith

omit hS in
lemma hotProb_nonneg (h : V → Bool) : 0 ≤ hotProb G S c p i h := unif_nonneg _ _

omit hS in
lemma stepProb_nonneg (h : V → Bool) : 0 ≤ stepProb G d S c p i h :=
  Finset.sum_nonneg fun a _ => mul_nonneg (mixLaw_nonneg h a) (by split_ifs <;> norm_num)

lemma stepProb_meet_ge (hd : 2 ≤ d) (h : V → Bool) : 1 / 6 ≤ stepProb G d S c p p h := by
  have h1 := topLaw_meet hd (hS (c p)).2.2 (c (p - 1)) (c (p + 1))
  have h2 := half_top_le (d := d) (S := S (c p)) (N := G.neighborFinset (c p)) h
    (fun t => t (c (p - 1)) = t (c (p + 1)))
  unfold stepProb
  simp only [loc_self]
  linarith

/-- The three indices around `p`. -/
lemma three_steps (hd : 2 ≤ d) (hc : PathCtx G c j) (hn : NoChord G c j) (hp : 1 ≤ p) (hpj : p < j)
    (h : V → Bool) : lowBound G d S c j p p h ≤
      stepProb G d S c p (p - 1) h * (stepProb G d S c p (p + 1) h * stepProb G d S c p p h) := by
  unfold lowBound
  rw [ite_eq_left rfl]
  split_ifs with hh
  · have key : ∀ i ≤ j, i ≠ p → tgt c p i = c p → (c i = c (p - 1) ∨ c i = c (p + 1)) →
        1 / 2 ≤ stepProb G d S c p i h := by
      intro i hi hip ht hci
      refine le_trans ?_ (stepProb_ge hS hd hc hp hpj hi hip h)
      have : hotProb G S c p i h = 1 := by
        refine unif_cand_eq_one (tgt_mem hc hp hpj hi hip) (by rw [ht]; exact hh.1) ?_
        intro v hv hvt
        obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
        refine hh.2 v (Finset.mem_filter.2 ⟨?_, ?_⟩)
        · rcases hci with e | e
          · exact Finset.mem_union_left _ (e ▸ hv2)
          · exact Finset.mem_union_right _ (e ▸ hv2)
        · rintro k hk rfl
          exact hvt (hn.eq_tgt hi hip hk (by simpa using hv2) hv1)
      rw [this]
      have : 0 ≤ 1 / (d : ℝ) * endLoss j i := mul_nonneg (by positivity) (endLoss_pos j i).le
      linarith
    have h1 := key (p - 1) (by omega) (by omega)
      (by rw [tgt, ite_eq_left (by omega), Nat.sub_add_cancel hp]) (Or.inl rfl)
    have h2 := key (p + 1) (by omega) (by omega)
      (by rw [tgt, ite_eq_right (by omega), Nat.add_sub_cancel]) (Or.inr rfl)
    have h3 := stepProb_meet_ge hS hd (c := c) (p := p) h
    calc (1 : ℝ) / 24 * 1 = 1 / 2 * (1 / 2 * (1 / 6)) := by norm_num
      _ ≤ _ := by gcongr
  · rw [mul_zero]
    exact mul_nonneg (stepProb_nonneg h) (mul_nonneg (stepProb_nonneg h) (stepProb_nonneg h))

omit hS in
lemma lowBound_nonneg (h : V → Bool) : 0 ≤ lowBound G d S c j p i h := by
  unfold lowBound
  split_ifs
  · norm_num
  · norm_num
  · have := (endLoss_pos j i).le
    have := hotProb_nonneg (G := G) (S := S) (c := c) (p := p) (i := i) h
    positivity

/-- For a fixed hot set, the product of the lower bounds is a lower bound. -/
lemma prod_lowBound_le (hd : 2 ≤ d) (hc : PathCtx G c j) (hn : NoChord G c j) (hp : 1 ≤ p)
    (hpj : p < j) (h : V → Bool) :
    ∏ i ∈ restIdx j p, lowBound G d S c j p i h ≤
      ∏ i ∈ range (j + 1), stepProb G d S c p i h := by
  have m1 : p - 1 ∈ range (j + 1) := by simp; omega
  have m2 : p + 1 ∈ (range (j + 1)).erase (p - 1) := by simp; omega
  have m3 : p ∈ restIdx j p := by simp [restIdx]; omega
  rw [← Finset.mul_prod_erase _ _ m1, ← Finset.mul_prod_erase _ _ m2,
    ← Finset.mul_prod_erase _ _ m3, ← Finset.mul_prod_erase (((range (j + 1)).erase (p - 1)).erase
      (p + 1)) _ m3, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => lowBound_nonneg h) ?_
  · rw [mul_assoc]; exact three_steps hS hd hc hn hp hpj h
  · refine Finset.prod_le_prod₀ (fun i _ => lowBound_nonneg h) fun i hi => ?_
    simp only [restIdx, Finset.mem_erase, Finset.mem_range] at hi
    rw [lowBound, ite_eq_right hi.1]
    exact stepProb_ge hS hd hc hp hpj (by omega) hi.1 h
  · exact mul_nonneg (mul_nonneg (stepProb_nonneg h) (stepProb_nonneg h)) (stepProb_nonneg h)

/-- All lower bounds increase with the heat on the path and decrease with the heat off the path. -/
lemma lowBound_mono (hc : PathCtx G c j) (hn : NoChord G c j) (hp : 1 ≤ p) (hpj : p < j)
    (hi : i ≤ j) {h h' : V → Bool} (h1 : ∀ k ≤ j, h (c k) = true → h' (c k) = true)
    (h2 : ∀ v, (∀ k ≤ j, c k ≠ v) → h' v = true → h v = true) :
    lowBound G d S c j p i h ≤ lowBound G d S c j p i h' := by
  unfold lowBound
  by_cases hip : i = p
  · rw [ite_eq_left hip, ite_eq_left hip]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    by_cases hh : h (c p) = true ∧ ∀ v ∈ rivals G c j p, h v = false
    · have hh' : h' (c p) = true ∧ ∀ v ∈ rivals G c j p, h' v = false := by
        refine ⟨h1 p hpj.le hh.1, fun v hv => ?_⟩
        by_contra hne
        have e := h2 v (Finset.mem_filter.1 hv).2 (by simpa using hne)
        rw [hh.2 v hv] at e
        exact Bool.false_ne_true e
      rw [ite_eq_left hh, ite_eq_left hh']
    · rw [ite_eq_right hh]
      split_ifs <;> norm_num
  · rw [ite_eq_right hip, ite_eq_right hip]
    have hk : ∃ k ≤ j, c k = tgt c p i := by
      unfold tgt
      split_ifs with hlt
      · exact ⟨i + 1, by omega, rfl⟩
      · exact ⟨i - 1, by omega, rfl⟩
    have : hotProb G S c p i h ≤ hotProb G S c p i h' := by
      refine unif_cand_mono (hS _).1 (tgt_mem hc hp hpj hi hip) ?_ ?_
      · obtain ⟨k, hk, e⟩ := hk
        rw [← e]; exact h1 k hk
      · intro v hv hvt
        obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
        refine h2 v ?_
        rintro k hk rfl
        exact hvt (hn.eq_tgt hi hip hk (by simpa using hv2) hv1)
    linarith

end Steps

end CriticalMixing.Shared
