import CriticalMixing.Shared.Counting
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The square sum of path weights

`pathSquare_of_pathMoment` derives `PathSquare` from `PathMoment`. Order the two paths of a pair by
length. For a path with `i ≥ 1` edges, the paths with at least `i` edges and the same endpoints have
total weight at most `C / i`, and the paths with `i` edges have total weight at most `(d + 1) / d`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The constant `C` bounds the first moment of the length over all simple paths. -/
def MomentBound (C : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 2 ≤ d → (∀ v, G.degree v ≤ d + 1) →
    ∀ x z : V, ∑ j ∈ range (Fintype.card V), (j : ℝ) * (simplePaths G x z j).card / (d : ℝ) ^ j ≤ C

lemma moment_le {C : ℝ} (hC : MomentBound C) (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (x z : V) (s : Finset ℕ) : ∑ j ∈ s, (j : ℝ) * (simplePaths G x z j).card / (d : ℝ) ^ j ≤ C := by
  refine le_trans ?_ (hC V G d hd hG x z)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j < Fintype.card V)]
  have h0 : ∑ j ∈ s.filter (fun j => ¬ j < Fintype.card V),
      (j : ℝ) * (simplePaths G x z j).card / (d : ℝ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [simplePaths_eq_empty (not_lt.1 (Finset.mem_filter.1 hj).2)]; simp
  rw [h0, add_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro j hj
  exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2

/-- **Tail bound.** The simple paths between two vertices with between `i ≥ 1` and `N` edges have
total weight at most `C / i`. -/
theorem tail_le {C : ℝ} (hC : MomentBound C) (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (x z : V) {i : ℕ} (hi : 1 ≤ i) (N : ℕ) :
    ∑ j ∈ Icc i N, ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j ≤ C / i := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  rw [le_div_iff₀ hi', Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (moment_le hC hd hG x z (Icc i N))
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

set_option linter.unusedVariables false in
/-- The square of a sum of nonnegative numbers, with the pairs ordered. -/
lemma sq_sum_le (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (N : ℕ) :
    (∑ i ∈ range (N + 1), w i) ^ 2 ≤
      2 * ∑ i ∈ range (N + 1), w i * ∑ j ∈ Icc i N, w j := by
  induction N with
  | zero => simp; nlinarith [hw 0, mul_nonneg (hw 0) (hw 0)]
  | succ N ih =>
    have e : ∑ i ∈ range (N + 1 + 1), w i * ∑ j ∈ Icc i (N + 1), w j =
        (∑ i ∈ range (N + 1), w i * ∑ j ∈ Icc i N, w j) +
          (∑ i ∈ range (N + 1), w i) * w (N + 1) + w (N + 1) * w (N + 1) := by
      rw [Finset.sum_range_succ, Finset.Icc_self, Finset.sum_singleton, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ N + 1 := by have := Finset.mem_range.1 hi; omega
      rw [Finset.sum_Icc_succ_top this, mul_add]
    rw [e, Finset.sum_range_succ]
    nlinarith [mul_nonneg (hw (N + 1)) (hw (N + 1))]

lemma harmonic_sum_le (N : ℕ) : ∑ i ∈ range N, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (N + 1) := by
  have h := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ range N, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [e] at h
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith [Real.log_le_log this (by linarith : (N : ℝ) ≤ N + 1)]

theorem square_le {C : ℝ} (h0 : 0 < C) (hC : MomentBound C) (hd : 2 ≤ d)
    (hG : ∀ v, G.degree v ≤ d + 1) (N : ℕ) (x : V) :
    ∑ z, pathWeight G d N x z ^ 2 ≤ (2 + 5 * C) * (1 + Real.log (N + 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set w : V → ℕ → ℝ := fun z j => ((simplePaths G x z j).card : ℝ) / (d : ℝ) ^ j with hw
  have hw0 : ∀ z j, 0 ≤ w z j := fun z j => by positivity
  have hlog : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  -- the path without edges
  have h1 : ∑ z, w z 0 * ∑ j ∈ Icc 0 N, w z j ≤ 1 + C := by
    have hz : ∀ z, w z 0 ≤ 1 := by
      intro z
      have := card_simplePaths_zero_le (G := G) x z
      have h : (simplePaths G x z 0).card ≤ 1 := this.trans (by split_ifs <;> omega)
      simp only [hw, pow_zero, div_one]
      exact_mod_cast h
    have ht : ∀ z, ∑ j ∈ Icc 0 N, w z j ≤ 1 + C := by
      intro z
      have e : Icc 0 N = insert 0 (Icc 1 N) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [e, Finset.sum_insert (by simp)]
      have := tail_le hC hd hG x z le_rfl N
      simp only [Nat.cast_one, div_one] at this
      exact add_le_add (hz z) this
    calc ∑ z, w z 0 * ∑ j ∈ Icc 0 N, w z j ≤ ∑ z, w z 0 * (1 + C) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ht z) (hw0 z 0)
      _ = (∑ z, w z 0) * (1 + C) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 + C) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          simpa [hw] using sum_pathWeight_zero_le G x
      _ = 1 + C := one_mul _
  -- the paths with `i + 1` edges
  have h2 : ∀ i, ∑ z, w z (i + 1) * ∑ j ∈ Icc (i + 1) N, w z j ≤
      3 / 2 * C * (1 / ((i : ℝ) + 1)) := by
    intro i
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    calc ∑ z, w z (i + 1) * ∑ j ∈ Icc (i + 1) N, w z j
        ≤ ∑ z, w z (i + 1) * (C / ((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw0 z _)
          have := tail_le hC hd hG x z (Nat.le_add_left 1 i) N
          push_cast at this
          exact this
      _ = (∑ z, w z (i + 1)) * (C / ((i : ℝ) + 1)) := by rw [Finset.sum_mul]
      _ ≤ 3 / 2 * (C / ((i : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (sum_pathWeight_level_le (by omega) hG x (Nat.le_add_left 1 i)).trans ?_
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
      _ = _ := by ring
  calc ∑ z, pathWeight G d N x z ^ 2
      ≤ ∑ z, 2 * ∑ i ∈ range (N + 1), w z i * ∑ j ∈ Icc i N, w z j :=
        Finset.sum_le_sum fun z _ => sq_sum_le (w z) (hw0 z) N
    _ = 2 * ((∑ i ∈ range N, ∑ z, w z (i + 1) * ∑ j ∈ Icc (i + 1) N, w z j) +
          ∑ z, w z 0 * ∑ j ∈ Icc 0 N, w z j) := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_range_succ']
    _ ≤ 2 * ((∑ i ∈ range N, 3 / 2 * C * (1 / ((i : ℝ) + 1))) + (1 + C)) := by
        gcongr with i _
        exact h2 i
    _ = 3 * C * (∑ i ∈ range N, 1 / ((i : ℝ) + 1)) + 2 * (1 + C) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 3 * C * (1 + Real.log (N + 1)) + 2 * (1 + C) := by
        gcongr
        exact harmonic_sum_le N
    _ ≤ (2 + 5 * C) * (1 + Real.log (N + 1)) := by
        nlinarith [mul_nonneg h0.le hlog]

theorem pathSquare_of_pathMoment (h : PathMoment) : PathSquare := by
  obtain ⟨C, h0, hC⟩ := h
  exact ⟨2 + 5 * C, by linarith, fun V _ G d hd hG N x => square_le h0 hC hd hG N x⟩

/-- **Large entries.** The entries of a row of path weights above `h` have sum at most
`C (1 + log (N + 1)) / h`. -/
theorem sum_large_le {C : ℝ} {N : ℕ} {x : V}
    (hC : ∑ z, pathWeight G d N x z ^ 2 ≤ C * (1 + Real.log (N + 1))) {h : ℝ} (hh : 0 < h) :
    ∑ z ∈ univ.filter (fun z => h < pathWeight G d N x z), pathWeight G d N x z ≤
      C * (1 + Real.log (N + 1)) / h := by
  rw [le_div_iff₀ hh, Finset.sum_mul]
  refine le_trans ?_ hC
  refine le_trans (Finset.sum_le_sum fun z hz => ?_)
    (Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _)
  have := (Finset.mem_filter.1 hz).2
  nlinarith [pathWeight_nonneg G d N x z]

end CriticalMixing.Shared
