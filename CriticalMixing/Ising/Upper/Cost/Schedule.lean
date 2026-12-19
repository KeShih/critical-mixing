import CriticalMixing.Statement
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The schedule of couplings

The couplings are lowered along `cpl d x = log ((d + x) / (d - x)) / 2`, so that
`tanh (cpl d x) = x / d`, for `x = k / N`. Then `cpl d 1` is the critical coupling, and the sums over the
rounds are power sums instead of Riemann sums: `∑_{k ≤ N} (k / N) ^ m ≤ 3 N / (m + 1)`.
-/

noncomputable section

open Finset

namespace CriticalMixing.IsingUpper.Cost

/-- The coupling with hyperbolic tangent `x / d`. -/
def cpl (d x : ℝ) : ℝ := Real.log ((d + x) / (d - x)) / 2

variable {d x x' : ℝ}

theorem tanh_cpl (h0 : 0 ≤ x) (hx : x < d) : Real.tanh (cpl d x) = x / d := by
  have h1 : 0 < d + x := by linarith
  have h2 : 0 < d - x := by linarith
  have hd : 0 < d := by linarith
  have e : Real.exp (2 * cpl d x) = (d + x) / (d - x) := by
    rw [cpl, mul_div_cancel₀ _ (by norm_num), Real.exp_log (div_pos h1 h2)]
  have hp := Real.exp_pos (cpl d x)
  have hn := Real.exp_pos (-cpl d x)
  have e2 : Real.exp (cpl d x) = (d + x) / (d - x) * Real.exp (-cpl d x) := by
    rw [← e, ← Real.exp_add]; congr 1; ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, e2, div_div_div_cancel_right₀ two_ne_zero]
  field_simp
  ring

theorem cpl_zero (hd : 0 < d) : cpl d 0 = 0 := by simp [cpl, hd.ne']

theorem cpl_one (Δ : ℕ) : cpl ((Δ : ℝ) - 1) 1 = betaC Δ := by
  rw [cpl, betaC]; congr 3 <;> ring

theorem cpl_mono (h0 : 0 ≤ x') (h : x' ≤ x) (hx : x < d) : cpl d x' ≤ cpl d x := by
  unfold cpl
  refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_)
    (by norm_num)
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

theorem cpl_nonneg (h0 : 0 ≤ x) (hx : x < d) : 0 ≤ cpl d x := by
  rw [← cpl_zero (h0.trans_lt hx)]; exact cpl_mono le_rfl h0 hx

/-- One round of size `δ` costs at most `4 δ / d`. -/
theorem round_cost (hd : 2 ≤ d) (h0 : 0 ≤ x') (h : x' ≤ x) (hx : x ≤ 1) :
    (Real.exp (4 * (cpl d x - cpl d x')) - 1) / 4 ≤ 4 * (x - x') / d := by
  have a1 : 0 < d + x := by linarith
  have a2 : 0 < d - x := by linarith
  have a3 : 0 < d + x' := by linarith
  have a4 : 0 < d - x' := by linarith
  set δ := x - x' with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  set r := (d + x) * (d - x') / ((d - x) * (d + x')) with hr
  have e : Real.exp (4 * (cpl d x - cpl d x')) = r ^ 2 := by
    have e1 : 4 * (cpl d x - cpl d x') = Real.log r + Real.log r := by
      rw [hr, Real.log_div (by positivity) (by positivity), Real.log_mul a1.ne' a4.ne',
        Real.log_mul a2.ne' a3.ne', cpl, cpl, Real.log_div a1.ne' a2.ne', Real.log_div a3.ne' a4.ne']
      ring
    rw [e1, Real.exp_add, Real.exp_log (by positivity), sq]
  have hr1 : r ≤ 1 + 4 * δ / d := by
    have e1 : r = 1 + 2 * d * δ / ((d - x) * (d + x')) := by
      rw [hr, hδ]; field_simp; ring
    rw [e1]
    have h1 : d * d ≤ 2 * ((d - x) * (d + x')) := by nlinarith
    have h2 : 2 * d * δ / ((d - x) * (d + x')) ≤ 4 * δ / d := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hδ0]
    linarith
  have hr0 : 0 < r := by positivity
  set y := δ / d with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ (by linarith)]; linarith
  have e2 : 4 * δ / d = 4 * y := by rw [hy]; ring
  rw [e, e2]
  rw [e2] at hr1
  nlinarith [mul_le_mul hr1 hr1 hr0.le (by linarith)]

/-- A power sum, by telescoping. -/
theorem sum_pow_le (m N : ℕ) :
    ((m : ℝ) + 1) * ∑ k ∈ range N, ((k : ℝ) + 1) ^ m ≤ ((N : ℝ) + 1) ^ (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : ((N : ℝ) + 1) ^ (m + 1) + (m + 1) * ((N : ℝ) + 1) ^ m ≤ ((N : ℝ) + 1 + 1) ^ (m + 1) := by
      have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hb := one_add_mul_le_pow (a := 1 / ((N : ℝ) + 1)) (by
        have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith) (m + 1)
      have h2 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((N : ℝ) + 1) ^ (m + 1))
      rw [← mul_pow] at h2
      have e1 : ((N : ℝ) + 1) * (1 + 1 / ((N : ℝ) + 1)) = (N : ℝ) + 1 + 1 := by field_simp
      have e2 : ((N : ℝ) + 1) ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1))) =
          ((N : ℝ) + 1) ^ (m + 1) + (m + 1) * ((N : ℝ) + 1) ^ m := by
        rw [pow_succ]; push_cast; field_simp
      rw [e1, e2] at h2
      exact h2
    push_cast
    linarith

/-- The average of `(k / N) ^ m` over the rounds. -/
theorem avg_pow_le {m N : ℕ} (hm : m + 1 ≤ N) :
    ∑ k ∈ range N, (((k : ℝ) + 1) / N) ^ m ≤ 3 * N * ((m : ℝ) + 1)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 := sum_pow_le m N
  have h2 : ((N : ℝ) + 1) ^ (m + 1) ≤ 3 * (N : ℝ) ^ (m + 1) := by
    have e1 : (N : ℝ) + 1 = N * (1 + 1 / N) := by field_simp
    rw [e1, mul_pow, mul_comm (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (1 + 1 / (N : ℝ)) ^ (m + 1) ≤ (1 + 1 / (N : ℝ)) ^ N :=
          pow_le_pow_right₀ (by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]) hm
      _ ≤ Real.exp (1 / N) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (N : ℝ))]) _
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
      _ ≤ 3 := Real.exp_one_lt_three.le
  simp_rw [div_pow]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have h3 : (∑ k ∈ range N, ((k : ℝ) + 1) ^ m) ≤ 3 * (N : ℝ) ^ (m + 1) * ((m : ℝ) + 1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans h2
  refine h3.trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-- The total over the rounds and the path lengths `m < M` with `m ≤ l`. -/
theorem total_le {M N l : ℕ} (hN : M ≤ N) :
    ∑ k ∈ range N, ∑ m ∈ range M, (if m ≤ l then (((k : ℝ) + 1) / N) ^ m else 0) ≤
      3 * N * (1 + Real.log (l + 1)) := by
  rw [Finset.sum_comm]
  have h1 : ∀ m ∈ range M, ∑ k ∈ range N, (if m ≤ l then (((k : ℝ) + 1) / N) ^ m else 0) ≤
      if m ≤ l then 3 * N * ((m : ℝ) + 1)⁻¹ else 0 := fun m hm => by
    split_ifs
    · exact avg_pow_le (by have := mem_range.1 hm; omega)
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter]
  have h2 : (range M).filter (fun m => m ≤ l) ⊆ range (l + 1) := fun m hm => by
    have := (mem_filter.1 hm).2
    exact mem_range.2 (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun m _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 := harmonic_le_one_add_log (l + 1)
  rw [harmonic] at h3
  push_cast at h3
  exact h3

end CriticalMixing.IsingUpper.Cost
