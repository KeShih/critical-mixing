import CriticalMixing.HardCore.Lower.TermFinal

/-!
# The sum over the number of internal pairs

For `M = S^2` the sum of the terms with `|S| = k` is at most a constant times `Λ^m / S` near `k = M`, with a
quartic exponential, and at most `S Λ^m e^{-cM}` otherwise.
-/

noncomputable section

open Finset

open scoped Nat

namespace CriticalMixing.HCLower

variable {d M m h k : ℕ} {c : ℝ}

/-- The prefactor of the coefficient belonging to `S`. -/
def preA (d k j : ℕ) : ℝ :=
  if 4 * (2 * j) ≤ 3 * ((d + 1) * k) then 120 / √(1 + min (((2 * j : ℕ) : ℝ)) k) else 1

lemma preA_nonneg (d k j : ℕ) : 0 ≤ preA d k j := by
  unfold preA; split_ifs <;> positivity

lemma preA_le (d k j : ℕ) : preA d k j ≤ 120 := by
  unfold preA
  split_ifs
  · have h0 : (0 : ℝ) ≤ min (((2 * j : ℕ) : ℝ)) k := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : 1 ≤ √(1 + min (((2 * j : ℕ) : ℝ)) k) := Real.one_le_sqrt.mpr (by linarith)
    exact div_le_self (by norm_num) h1
  · norm_num

lemma preA_coef (hd : 2 ≤ d) (hc : 0 < c) (H : OneVarAt c) {j : ℕ} (hk : 1 ≤ k)
    (hj : 2 * j ≤ k * (d + 1)) :
    coef d k (2 * j) ≤ preA d k j * (Lam d ^ k * Real.exp (mainT d k (2 * j))) := by
  have hLam := Lam_pos hd
  unfold preA
  split_ifs with h1
  · refine (coef_sharp' hd hc.le H (by omega) h1).trans ?_
    have h2 : Real.exp (-(k * defi c d k (2 * j))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (defi_nonneg hc.le d k (2 * j))
      linarith
    have h3 : Lam d ^ k * Real.exp (-(k * defi c d k (2 * j))) * Real.exp (mainT d k (2 * j)) ≤
        Lam d ^ k * Real.exp (mainT d k (2 * j)) := by
      calc _ ≤ Lam d ^ k * 1 * Real.exp (mainT d k (2 * j)) := by gcongr
        _ = _ := by rw [mul_one]
    gcongr
  · rw [one_mul]; exact coef_crude hd hc.le H (by rw [mul_comm (d + 1)]; exact hj)

/-- Near the critical count the prefactor is of order `1/S`. -/
lemma preA_near {j : ℕ} {S : ℝ} (P : Par d M m h k j) (hS : 1 ≤ S) (hMS : (M : ℝ) = S ^ 2)
    (h1 : M ≤ 2 * k) (h2 : 2 * k ≤ 3 * M) :
    preA d k j * Real.exp (-(Jn d h k j / 24)) ≤ 875520 / S := by
  have hS0 : 0 < S := by linarith
  have rM0 : (0 : ℝ) < M := by rw [hMS]; positivity
  have r1 : (M : ℝ) ≤ 2 * k := by exact_mod_cast h1
  have r2 : 2 * (k : ℝ) ≤ 3 * M := by exact_mod_cast h2
  have hJ0 := P.J_nonneg'
  set r : ℝ := ((2 * j : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  set r0 : ℝ := (k : ℝ) ^ 2 / M with hr0def
  have hr0lo : (M : ℝ) / 4 ≤ r0 := by
    rw [hr0def, div_le_div_iff₀ (by norm_num) rM0]; nlinarith
  have hr0hi : r0 ≤ 9 / 4 * M := by
    rw [hr0def, div_le_iff₀ rM0]; nlinarith
  have hr0k : r0 ≤ 3 / 2 * k := by
    rw [hr0def, div_le_iff₀ rM0]; nlinarith
  have hexp1 : Real.exp (-(Jn d h k j / 24)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  by_cases hgood : 4 * (2 * j) ≤ 3 * ((d + 1) * k) ∧ r0 ≤ 2 * r
  · -- both counts are of order `M`
    have hmin : (M : ℝ) / 8 ≤ min r k := le_min (by linarith [hgood.2]) (by linarith)
    have h3 : preA d k j = 120 / √(1 + min r k) := by unfold preA; rw [ite_eq_left hgood.1]
    have h4 : S / 3 ≤ √(1 + min r k) := by
      apply Real.le_sqrt_of_sq_le
      rw [hMS] at hmin; nlinarith
    calc preA d k j * Real.exp (-(Jn d h k j / 24)) ≤ 120 / √(1 + min r k) * 1 := by
          rw [h3]; gcongr
      _ ≤ 120 / (S / 3) := by rw [mul_one]; gcongr
      _ = 360 / S := by field_simp; norm_num
      _ ≤ 875520 / S := by gcongr; norm_num
  · -- far from the centre
    have hfar : (M : ℝ) / 8 ≤ |r - r0| := by
      rcases not_and_or.mp hgood with h3 | h3
      · have h4 : 3 * ((d + 1) * k) < 4 * (2 * j) := not_le.mp h3
        have h5 : 3 * (((d : ℝ) + 1) * k) ≤ 4 * r := by rw [hr]; exact_mod_cast h4.le
        have h6 := two_le_cast P.hd
        have h7 : 9 * (k : ℝ) ≤ 4 * r := by nlinarith
        have := le_abs_self (r - r0)
        linarith
      · have h4 := not_le.mp h3
        have := neg_abs_le (r - r0)
        linarith
    have h3 := (quad_far hr0 P.r0_pos rM0 hr0hi hfar).trans P.J_quad
    have h4 : Real.exp (-(Jn d h k j / 24)) ≤ 7296 / M := by
      calc Real.exp (-(Jn d h k j / 24)) ≤ Real.exp (-((M : ℝ) / 7296)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ ≤ 1 / ((M : ℝ) / 7296) := exp_neg_le_inv (by positivity)
        _ = 7296 / M := by field_simp
    have h5 : (7296 : ℝ) / M ≤ 7296 / S := by
      gcongr; rw [hMS]; nlinarith
    calc preA d k j * Real.exp (-(Jn d h k j / 24)) ≤ 120 * (7296 / S) := by
          gcongr
          · exact preA_le d k j
          · exact h4.trans h5
      _ = 875520 / S := by ring

/-- The sum of the remaining exponential. -/
lemma sum_exp_J {S : ℝ} (hS : 1 ≤ S) (hMS : (M : ℝ) = S ^ 2) (hk100 : k ≤ 100 * M)
    (P : ∀ j ∈ range (k * (d + 1) / 2 + 1), Par d M m h k j) :
    ∑ j ∈ range (k * (d + 1) / 2 + 1), Real.exp (-(Jn d h k j / 24)) ≤ 1500000 * S := by
  have hS0 : 0 < S := by linarith
  set r0 : ℝ := (k : ℝ) ^ 2 / M with hr0def
  set t : ℝ := 1 / (240024 * S) with ht
  have ht0 : 0 < t := by positivity
  have hterm : ∀ j ∈ range (k * (d + 1) / 2 + 1), Real.exp (-(Jn d h k j / 24)) ≤
      3 * Real.exp (-(t * |(j : ℝ) - r0 / 2|)) := by
    intro j hj
    have Pj := P j hj
    have h1 := quad_linear_scale (r := ((2 * j : ℕ) : ℝ)) (Nat.cast_nonneg _) Pj.r0_pos hS
      (by norm_num : (0 : ℝ) ≤ 10000) (by rw [← hMS]; exact Pj.r0_le hk100)
    have h2 := h1.trans Pj.J_quad
    have h3 : |((2 * j : ℕ) : ℝ) - (k : ℝ) ^ 2 / M| = 2 * |(j : ℝ) - r0 / 2| := by
      rw [← hr0def]; push_cast
      rw [show 2 * (j : ℝ) - r0 = 2 * (j - r0 / 2) by ring, abs_mul, abs_of_pos two_pos]
    rw [h3] at h2
    have h4 : t * |(j : ℝ) - r0 / 2| = 2 * |(j : ℝ) - r0 / 2| / S / (10000 + 1) / 48 := by
      rw [ht]; field_simp; ring
    have h5 : -(Jn d h k j / 24) ≤ 1 + -(t * |(j : ℝ) - r0 / 2|) := by
      rw [h4]; linarith
    calc Real.exp (-(Jn d h k j / 24)) ≤ Real.exp (1 + -(t * |(j : ℝ) - r0 / 2|)) :=
          Real.exp_le_exp.mpr h5
      _ = Real.exp 1 * Real.exp (-(t * |(j : ℝ) - r0 / 2|)) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(t * |(j : ℝ) - r0 / 2|)) := by
          have := Real.exp_one_lt_d9
          gcongr; linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h6 := two_sided ht0 (r0 / 2) (k * (d + 1) / 2 + 1)
  have h7 : 1 / t = 240024 * S := by rw [ht]; field_simp
  rw [h7] at h6
  linarith

/-- The sum over the number of internal pairs. -/
def row (d m h k : ℕ) : ℝ := ∑ j ∈ range (k * (d + 1) / 2 + 1), term d m h k j

lemma row_le {S B : ℝ} (hS : 1 ≤ S) (hMS : (M : ℝ) = S ^ 2) (hc : 0 < c) (hc1 : c ≤ 1)
    (H : OneVarAt c) (hk100 : k ≤ 100 * M) (hB : 0 ≤ B)
    (P : ∀ j ∈ range (k * (d + 1) / 2 + 1), Par d M m h k j)
    (hpre : ∀ j ∈ range (k * (d + 1) / 2 + 1), preA d k j * Real.exp (-(Jn d h k j / 24)) ≤ B) :
    row d m h k ≤ 2484432000000 * (B * S / √((k : ℝ) + 1)) * (Lam d ^ m *
      Real.exp (-(c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4))))) := by
  have hd : 2 ≤ d := (P 0 (by simp)).hd
  have hLam := Lam_pos hd
  have s1 : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  set E := Real.exp (-(c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4)))) with hE
  have hterm : ∀ j ∈ range (k * (d + 1) / 2 + 1), term d m h k j ≤
      1656288 * B / √((k : ℝ) + 1) * Lam d ^ m * E * Real.exp (-(Jn d h k j / 24)) := by
    intro j hj
    have Pj := P j hj
    have h1 := term_final hc hc1 H Pj hk100 (preA_nonneg d k j)
      (preA_coef hd hc H Pj.hk Pj.hj)
    refine h1.trans ?_
    calc 1656288 * (preA d k j * Real.exp (-(Jn d h k j / 24))) * Real.exp (-(Jn d h k j / 24))
          / √((k : ℝ) + 1) * Lam d ^ m * E
        ≤ 1656288 * B * Real.exp (-(Jn d h k j / 24)) / √((k : ℝ) + 1) * Lam d ^ m * E := by
          have := hpre j hj
          gcongr
      _ = _ := by ring
  unfold row
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h2 := sum_exp_J hS hMS hk100 P
  calc _ ≤ 1656288 * B / √((k : ℝ) + 1) * Lam d ^ m * E * (1500000 * S) := by gcongr
    _ = _ := by ring

end CriticalMixing.HCLower
