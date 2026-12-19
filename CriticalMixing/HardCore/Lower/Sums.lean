import CriticalMixing.HardCore.Lower.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Elementary sums

A two-sided exponential of width `v` sums to at most a constant times `v`. The Gaussian and quartic
exponents are first bounded below by linear ones.
-/

noncomputable section

open Finset

namespace CriticalMixing.HCLower

/-- One-sided geometric sum. -/
lemma geom_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ∑ j ∈ range N, Real.exp (-(t * j)) ≤ 1 + 1 / t := by
  have h1 : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h0 : 0 < Real.exp (-t) := Real.exp_pos _
  have e : ∀ j ∈ range N, Real.exp (-(t * j)) = Real.exp (-t) ^ j := fun j _ => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Finset.sum_congr rfl e]
  refine ((summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun i _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one h0.le h1, inv_le_iff_one_le_mul₀ (by linarith)]
  have h2 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by linarith)
    have := Real.add_one_le_exp t; linarith
  have h3 : (1 + 1 / t) * (1 - 1 / (1 + t)) = 1 := by field_simp; ring
  have h4 : 0 ≤ 1 + 1 / t := by positivity
  calc (1 : ℝ) = (1 + 1 / t) * (1 - 1 / (1 + t)) := h3.symm
    _ ≤ (1 + 1 / t) * (1 - Real.exp (-t)) := mul_le_mul_of_nonneg_left (by linarith) h4

/-- Two-sided exponential sum around a real centre. -/
lemma two_sided {t : ℝ} (ht : 0 < t) (y : ℝ) (N : ℕ) :
    ∑ r ∈ range N, Real.exp (-(t * |(r : ℝ) - y|)) ≤ 2 * (1 + 1 / t) := by
  set n0 := ⌈y⌉₊ with hn0
  rw [← Finset.sum_filter_add_sum_filter_not (range N) (fun r => n0 ≤ r)]
  have hA : ∑ r ∈ (range N).filter (fun r => n0 ≤ r), Real.exp (-(t * |(r : ℝ) - y|))
      ≤ 1 + 1 / t := by
    refine le_trans ?_ (geom_le ht N)
    calc ∑ r ∈ (range N).filter (fun r => n0 ≤ r), Real.exp (-(t * |(r : ℝ) - y|))
        ≤ ∑ r ∈ (range N).filter (fun r => n0 ≤ r), Real.exp (-(t * ((r - n0 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := (Finset.mem_filter.mp hr).2
          rw [Nat.cast_sub hr']
          have h1 : y ≤ n0 := Nat.le_ceil y
          have h2 : (n0 : ℝ) ≤ r := by exact_mod_cast hr'
          apply Real.exp_le_exp.mpr
          have h3 := le_abs_self ((r : ℝ) - y)
          nlinarith
      _ = ∑ j ∈ ((range N).filter (fun r => n0 ≤ r)).image (fun r => r - n0),
            Real.exp (-(t * (j : ℝ))) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          simp only at hab; omega
      _ ≤ ∑ j ∈ range N, Real.exp (-(t * j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le
          intro j hj
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
          have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          rw [Finset.mem_range]; omega
  have hB : ∑ r ∈ (range N).filter (fun r => ¬n0 ≤ r), Real.exp (-(t * |(r : ℝ) - y|))
      ≤ 1 + 1 / t := by
    refine le_trans ?_ (geom_le ht n0)
    calc ∑ r ∈ (range N).filter (fun r => ¬n0 ≤ r), Real.exp (-(t * |(r : ℝ) - y|))
        ≤ ∑ r ∈ (range N).filter (fun r => ¬n0 ≤ r), Real.exp (-(t * ((n0 - 1 - r : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r < n0 := not_le.mp (Finset.mem_filter.mp hr).2
          have h1 : ((n0 - 1 - r : ℕ) : ℝ) = (n0 : ℝ) - 1 - r := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          have hy : 0 < y := by
            by_contra h
            have : n0 = 0 := Nat.ceil_eq_zero.mpr (not_lt.mp h)
            omega
          have h2 : (n0 : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
          have h3 := neg_abs_le ((r : ℝ) - y)
          rw [h1]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = ∑ j ∈ ((range N).filter (fun r => ¬n0 ≤ r)).image (fun r => n0 - 1 - r),
            Real.exp (-(t * (j : ℝ))) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          simp only at hab; omega
      _ ≤ ∑ j ∈ range n0, Real.exp (-(t * j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le
          intro j hj
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hr).2
          rw [Finset.mem_range]; omega
  linarith

/-- The quadratic exponent dominates a linear one. -/
lemma quad_linear {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    s / (a + 1) - 1 ≤ s ^ 2 / (a + s) := by
  rcases le_total s 1 with h | h
  · have h1 : s / (a + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 0 ≤ s ^ 2 / (a + s) := by positivity
    linarith
  · have h1 : s / (a + 1) ≤ s ^ 2 / (a + s) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ s) ha) (sub_nonneg.mpr h)]
    linarith

/-- The quartic exponent dominates a linear one. -/
lemma quartic_linear {s : ℝ} (_hs : 0 ≤ s) : s - 1 ≤ s ^ 4 := by
  rcases le_total s 1 with h | h
  · have : 0 ≤ s ^ 4 := by positivity
    linarith
  · have : s ^ 1 ≤ s ^ 4 := pow_le_pow_right₀ h (by norm_num)
    rw [pow_one] at this; linarith

end CriticalMixing.HCLower
