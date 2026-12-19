import CriticalMixing.HardCore.Lower.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Even values of a hypergeometric variable

`hyp P R K r = C(P, r) C(R, K - r)`. If the mean is at most `3/4` of a threshold `T`, then a constant fraction of
the mass sits on even values at most `T + 1`: Markov's inequality, then each odd value is compared with its
successor.
-/

noncomputable section

open Finset

namespace CriticalMixing.HCLower

/-- The unnormalized hypergeometric mass function. -/
def hyp (P R K r : ℕ) : ℝ := (P.choose r : ℝ) * (R.choose (K - r) : ℝ)

lemma hyp_nonneg (P R K r : ℕ) : 0 ≤ hyp P R K r := by unfold hyp; positivity

lemma hyp_sum (P R K : ℕ) : ∑ r ∈ range (K + 1), hyp P R K r = ((P + R).choose K : ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast; rfl

/-- The first moment. -/
lemma hyp_mean (P R K : ℕ) :
    ((P : ℝ) + R) * ∑ r ∈ range (K + 1), (r : ℝ) * hyp P R K r
      = P * K * ((P + R).choose K : ℝ) := by
  rcases K with _ | K
  · simp
  rcases P with _ | P
  · have : ∀ r ∈ range (K + 1 + 1), (r : ℝ) * hyp 0 R (K + 1) r = 0 := by
      intro r _
      rcases r with _ | r
      · simp
      · simp [hyp]
    rw [Finset.sum_eq_zero this]; simp
  have h1 : ∑ r ∈ range (K + 1 + 1), (r : ℝ) * hyp (P + 1) R (K + 1) r
      = (P + 1) * ((P + R).choose K : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← hyp_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold hyp
    have h2 := Nat.add_one_mul_choose_eq P r
    have h3 : ((P : ℝ) + 1) * (P.choose r : ℝ) = ((P + 1).choose (r + 1) : ℝ) * (r + 1) := by
      exact_mod_cast h2
    rw [Nat.add_sub_add_right]
    push_cast
    linear_combination (-(R.choose (K - r) : ℝ)) * h3
  have h4 := Nat.add_one_mul_choose_eq (P + R) K
  have h5 : ((P : ℝ) + R + 1) * ((P + R).choose K : ℝ)
      = ((P + R + 1).choose (K + 1) : ℝ) * (K + 1) := by exact_mod_cast h4
  rw [h1, show P + 1 + R = P + R + 1 by ring]
  push_cast
  linear_combination ((P : ℝ) + 1) * h5

/-- Markov's inequality: at least a quarter of the mass is at most `T`. -/
lemma hyp_markov {P R K T : ℕ} (hT : 4 * (P * K) ≤ 3 * ((T + 1) * (P + R))) :
    ((P + R).choose K : ℝ) / 4 ≤ ∑ r ∈ (range (K + 1)).filter (fun r => r ≤ T), hyp P R K r := by
  rcases Nat.eq_zero_or_pos (P + R) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : P = 0 ∧ R = 0 := by omega
    rcases K with _ | K
    · simp [hyp, Finset.filter_singleton]; norm_num
    · simp only [add_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_div]
      exact Finset.sum_nonneg fun r _ => hyp_nonneg _ _ _ _
  have hG : (0 : ℝ) < (P : ℝ) + R := by exact_mod_cast h0
  have h1 := hyp_mean P R K
  have h2 := hyp_sum P R K
  rw [← Finset.sum_filter_add_sum_filter_not (range (K + 1)) (fun r => r ≤ T)] at h2
  have h3 : ((T : ℝ) + 1) * ∑ r ∈ (range (K + 1)).filter (fun r => ¬r ≤ T), hyp P R K r
      ≤ ∑ r ∈ range (K + 1), (r : ℝ) * hyp P R K r := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
        mul_nonneg (Nat.cast_nonneg r) (hyp_nonneg _ _ _ _))
    have : T + 1 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
    have h4 : (T : ℝ) + 1 ≤ r := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h4 (hyp_nonneg _ _ _ _)
  have h5 : (4 : ℝ) * (P * K) ≤ 3 * ((T + 1) * (P + R)) := by exact_mod_cast hT
  set C := ((P + R).choose K : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  set X := ∑ r ∈ (range (K + 1)).filter (fun r => ¬r ≤ T), hyp P R K r with hX
  have h6 : ((T : ℝ) + 1) * ((P + R) * X) ≤ ((T : ℝ) + 1) * ((P + R) * (3 / 4 * C)) := by
    calc ((T : ℝ) + 1) * ((P + R) * X) = (P + R) * (((T : ℝ) + 1) * X) := by ring
      _ ≤ (P + R) * ∑ r ∈ range (K + 1), (r : ℝ) * hyp P R K r := by gcongr
      _ = P * K * C := h1
      _ ≤ 3 / 4 * ((T + 1) * (P + R)) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC0; linarith
      _ = _ := by ring
  have h7 : X ≤ 3 / 4 * C :=
    le_of_mul_le_mul_left (le_of_mul_le_mul_left h6 (by positivity)) hG
  linarith

/-- An odd value is controlled by its successor. -/
lemma hyp_succ {P R K r : ℕ} {B : ℝ} (hB : 0 ≤ B) (hrK : r < K) (hrP : r < P)
    (h : ((r : ℝ) + 1) * (R - K + r + 1) ≤ B * (((P : ℝ) - r) * ((K : ℝ) - r))) :
    hyp P R K r ≤ B * hyp P R K (r + 1) := by
  have h1 := Nat.choose_succ_right_eq P r
  have h2 := Nat.choose_succ_right_eq R (K - r - 1)
  rw [show K - r - 1 + 1 = K - r by omega] at h2
  have hK : ((K - r : ℕ) : ℝ) = (K : ℝ) - r := by rw [Nat.cast_sub hrK.le]
  have hP : ((P - r : ℕ) : ℝ) = (P : ℝ) - r := by rw [Nat.cast_sub hrP.le]
  have h1' : (P.choose (r + 1) : ℝ) * (r + 1) = P.choose r * ((P : ℝ) - r) := by
    rw [← hP]; exact_mod_cast h1
  have a1 : (0 : ℝ) < (P : ℝ) - r := by rw [← hP]; exact_mod_cast (by omega : 0 < P - r)
  have a2 : (0 : ℝ) < (K : ℝ) - r := by rw [← hK]; exact_mod_cast (by omega : 0 < K - r)
  unfold hyp
  rw [show K - (r + 1) = K - r - 1 by omega]
  by_cases hR : K - r - 1 ≤ R
  · have h2' : (R.choose (K - r) : ℝ) * ((K : ℝ) - r)
        = R.choose (K - r - 1) * ((R : ℝ) - K + r + 1) := by
      have e : ((R - (K - r - 1) : ℕ) : ℝ) = (R : ℝ) - K + r + 1 := by
        rw [Nat.cast_sub hR, show K - r - 1 = K - (r + 1) by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      rw [← hK, ← e]; exact_mod_cast h2
    set c1 := (P.choose r : ℝ)
    set c2 := (R.choose (K - r) : ℝ)
    set c3 := (P.choose (r + 1) : ℝ)
    set c4 := (R.choose (K - r - 1) : ℝ)
    have p3 : 0 ≤ c3 := Nat.cast_nonneg _
    have p4 : 0 ≤ c4 := Nat.cast_nonneg _
    have e : (((P : ℝ) - r) * ((K : ℝ) - r)) * (c1 * c2)
        = ((r : ℝ) + 1) * (R - K + r + 1) * (c3 * c4) := by
      calc (((P : ℝ) - r) * ((K : ℝ) - r)) * (c1 * c2)
          = (c1 * ((P : ℝ) - r)) * (c2 * ((K : ℝ) - r)) := by ring
        _ = _ := by rw [← h1', h2']; ring
    refine le_of_mul_le_mul_left ?_ (mul_pos a1 a2)
    rw [e]
    calc ((r : ℝ) + 1) * (R - K + r + 1) * (c3 * c4)
        ≤ B * (((P : ℝ) - r) * ((K : ℝ) - r)) * (c3 * c4) :=
          mul_le_mul_of_nonneg_right h (mul_nonneg p3 p4)
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : R < K - r)]
    simp only [Nat.cast_zero, mul_zero]
    positivity

/-- **Even values carry a constant fraction of the mass.** -/
theorem hyp_even {P R K T : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hT : 4 * (P * K) ≤ 3 * ((T + 1) * (P + R))) (hTK : T < K) (hTP : T < P)
    (h : ∀ r ≤ T, ((r : ℝ) + 1) * (R - K + r + 1) ≤ B * (((P : ℝ) - r) * ((K : ℝ) - r))) :
    ((P + R).choose K : ℝ) / 4 ≤
      (1 + B) * ∑ r ∈ (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1), hyp P R K r := by
  refine (hyp_markov hT).trans ?_
  set F := (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1) with hF
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun r => Even r), one_add_mul]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hyp_nonneg _ _ _ _
    intro r hr
    simp only [mem_filter] at hr
    exact Finset.mem_filter.mpr ⟨hr.1.1, hr.2, by omega⟩
  · rw [Finset.mul_sum]
    calc _ ≤ ∑ r ∈ ((range (K + 1)).filter (fun r => r ≤ T)).filter (fun r => ¬Even r),
            B * hyp P R K (r + 1) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          exact hyp_succ hB (by omega) (by omega) (h r hr')
      _ = ∑ s ∈ (((range (K + 1)).filter (fun r => r ≤ T)).filter (fun r => ¬Even r)).image
            (fun r => r + 1), B * hyp P R K s := by
          rw [Finset.sum_image]; intro a _ b _ hab; simpa using hab
      _ ≤ ∑ s ∈ F, B * hyp P R K s := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            mul_nonneg hB (hyp_nonneg _ _ _ _)
          intro s hs
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
          simp only [mem_filter, mem_range] at hr
          refine Finset.mem_filter.mpr ⟨by rw [Finset.mem_range]; omega, ?_, by omega⟩
          exact (Nat.not_even_iff_odd.mp hr.2).add_one

end CriticalMixing.HCLower
