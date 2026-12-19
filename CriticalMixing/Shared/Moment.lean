import CriticalMixing.Shared.Ranking
import CriticalMixing.Shared.Reduce
import CriticalMixing.Shared.Square

/-!
# The first moment of the length of simple paths

`pathMoment` is the first bound of Lemma 4.3 of the hard-core paper. With uniform rankings, a path
with `j ≥ 2` edges has probability at least `(4 / 27) / d ^ j` at every meeting index.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The loss at the two ends of a path, where all `d + 1` slots are available. -/
def endLoss (j i : ℕ) : ℝ := (if i = 0 then 2 / 3 else 1) * (if i = j then 2 / 3 else 1)

lemma endLoss_pos (j i : ℕ) : 0 < endLoss j i := by
  unfold endLoss; split_ifs <;> norm_num

lemma endLoss_end {j i : ℕ} (hj : 1 ≤ j) (h : i = 0 ∨ i = j) : endLoss j i = 2 / 3 := by
  unfold endLoss
  rcases h with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_left rfl]; norm_num

lemma endLoss_mid {j i : ℕ} (h0 : i ≠ 0) (h : i ≠ j) : endLoss j i = 1 := by
  simp [endLoss, h0, h]

lemma prod_endLoss (j : ℕ) : ∏ i ∈ range (j + 1), endLoss j i = (2 / 3) * (2 / 3) := by
  unfold endLoss
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq', ite_eq_left (by simp),
    ite_eq_left (by simp)]

lemma first_le (hd : 2 ≤ d) : 1 / (d : ℝ) * (2 / 3) ≤ 1 / ((d : ℝ) + 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- A ranking follows the path at an index other than the meeting index. -/
lemma topLaw_loc (hd : 2 ≤ d) {S : V → Finset V}
    (hS : ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1)
    {c : ℕ → V} {j p i : ℕ} (h : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) (hi : i ≤ j)
    (hip : i ≠ p) :
    1 / (d : ℝ) * endLoss j i ≤
      ∑ ab, topLaw d (S (c i)) ab * if Loc c p i (topNext ab) then 1 else 0 := by
  simp only [loc_iff hip]
  have ht : tgt c p i ∈ S (c i) := (hS _).1 (by simpa using h.adj_tgt hp hpj hi hip)
  by_cases he : i = 0 ∨ i = j
  · rw [endLoss_end (by omega) he, h.arr_end hp hpj he]
    exact (first_le hd).trans (topLaw_first hd (hS _).2.2 (hS _).2.1 ht)
  · push Not at he
    rw [endLoss_mid he.1 he.2, mul_one]
    exact topLaw_step hd (hS _).2.2 ((hS _).1 (by simpa using h.adj_arr hi hip he.1 he.2)) ht
      (h.arr_ne_tgt hpj hi hip he.1 he.2)

lemma prob_topLaw_ge (hd : 2 ≤ d) {S : V → Finset V}
    (hS : ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1)
    {c : ℕ → V} {j p : ℕ} (h : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) :
    4 / 27 / (d : ℝ) ^ j ≤ prob topNext (fun v => topLaw d (S v)) c j p := by
  have hd' : (0 : ℝ) < d := by positivity
  have e : 4 / 27 / (d : ℝ) ^ j =
      ∏ i ∈ range (j + 1), 1 / (d : ℝ) * endLoss j i * if i = p then (d : ℝ) / 3 else 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_endLoss, Finset.prod_const,
      Finset.prod_ite_eq', ite_eq_left (by simp; omega), Finset.card_range, div_pow, one_pow, pow_succ]
    field_simp
    norm_num
  rw [e, prob]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
  · have := endLoss_pos j i
    split_ifs <;> positivity
  · have hi : i ≤ j := by have := Finset.mem_range.1 hi; omega
    by_cases hip : i = p
    · subst hip
      rw [ite_eq_left rfl, endLoss_mid (by omega) (by omega)]
      simp only [loc_self]
      refine le_trans (le_of_eq ?_) (topLaw_meet hd (hS _).2.2 _ _)
      field_simp
    · rw [ite_eq_right hip, mul_one]
      exact topLaw_loc hd hS h hp hpj hi hip

lemma moment_large (hd : 2 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hG : ∀ v, G.degree v ≤ d + 1)
    (x z : V) (M : ℕ) :
    ∑ j ∈ range M, (j : ℝ) * (simplePaths G x z j).card / (d : ℝ) ^ j ≤ 28 := by
  obtain ⟨S, hS⟩ := exists_slots hV hG
  have h := moment_of_prob (G := G) (by omega : 1 ≤ d) x z (fun _ => True)
    (fun l p => prob topNext (fun v => topLaw d (S v)) (pathFun z l) (l.length - 1) p)
    (κ := 4 / 27) (by norm_num)
    (fun P hP => sum_prob_le_two topNext _ (fun _ _ => topLaw_nonneg _)
      (fun v => sum_topLaw hd (hS v).2.2) x z P hP)
    (fun j l hl _ p hp hpj => by
      have h5 := (mem_simplePaths.1 hl).2.2.2.2
      simp only [h5, Nat.add_sub_cancel]
      exact prob_topLaw_ge hd hS (pathCtx_of_mem hl) hp hpj) M
  simp only [Finset.filter_true] at h
  refine h.trans ?_
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd'
  linarith

theorem momentBound : MomentBound 28 := by
  intro V _ G d hd hG x z
  obtain ⟨W, _, H, f, hf, hadj, hH, hW, -⟩ := exists_large G d hG
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (moment_large hd hW hH (f x) (f z) (Fintype.card V))
  have := card_simplePaths_le_of_embedding hf hadj x z j (Q := fun _ => True) (Q' := fun _ => True)
    fun _ _ => trivial
  simp only [Finset.filter_true] at this
  gcongr

/-- **Lemma 4.3 of the hard-core paper, all simple paths.** -/
theorem pathMoment : PathMoment := ⟨28, by norm_num, momentBound⟩

/-- **The second bound in (5.2) of the Ising paper.** -/
theorem pathSquare : PathSquare := pathSquare_of_pathMoment pathMoment

/-- The paths between two vertices with between `i ≥ 1` and `N` edges have weight at most `28 / i`. -/
theorem pathTail (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (x z : V) {i : ℕ} (hi : 1 ≤ i)
    (N : ℕ) : ∑ j ∈ Icc i N, ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j ≤ 28 / i :=
  tail_le momentBound hd hG x z hi N

/-- The entries above `h` of a row of path weights have sum at most `142 (1 + log (N + 1)) / h`. -/
theorem pathLarge (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (N : ℕ) (x : V) {h : ℝ}
    (hh : 0 < h) :
    ∑ z ∈ univ.filter (fun z => h < pathWeight G d N x z), pathWeight G d N x z ≤
      142 * (1 + Real.log (N + 1)) / h := by
  refine sum_large_le ?_ hh
  have := square_le (by norm_num) momentBound hd hG N x
  norm_num at this ⊢
  exact this

end CriticalMixing.Shared
