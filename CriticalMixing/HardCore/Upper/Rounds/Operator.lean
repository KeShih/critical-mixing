import CriticalMixing.HardCore.Upper.Setup

/-!
# The response matrix of a reference law

Let `c` be a symmetric matrix with `∑ i, |c i j| ≤ R v j`. The matrix `c i j / v j` has norm at most `R`
on `ℓ¹`. On `ℓ²` with weights `1 / w`, where `c₁ w ≤ v ≤ w`, its square norm is at most `R² / c₁`.
Entries with `v j = 0` vanish, so no condition is needed at fixed sites.
-/

noncomputable section

open Finset

namespace CriticalMixing.HardCoreUpper.Rounds

variable {ι : Type} [Fintype ι] {c : ι → ι → ℝ} {v w x : ι → ℝ} {R c₁ : ℝ}

theorem op_l1 (hv : ∀ j, 0 ≤ v j) (hR : 0 ≤ R) (hc : ∀ j, ∑ i, |c i j| ≤ R * v j) (J : Finset ι) :
    ∑ i, |∑ j ∈ J, c i j / v j * x j| ≤ R * ∑ j, |x j| := by
  have h1 : ∑ i, |∑ j ∈ J, c i j / v j * x j| ≤ ∑ i, ∑ j, |c i j| / v j * |x j| := by
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun j => ?_)
    · rw [abs_mul, abs_div, abs_of_nonneg (hv j)]
    · exact mul_nonneg (div_nonneg (abs_nonneg _) (hv j)) (abs_nonneg _)
  refine h1.trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases (hv j).eq_or_lt with h | h
  · rw [← h, div_zero]; exact hR
  · exact (div_le_iff₀ h).2 (hc j)

theorem op_l2 (hv : ∀ j, 0 ≤ v j) (hR : 0 ≤ R) (hc : ∀ j, ∑ i, |c i j| ≤ R * v j)
    (hsymm : ∀ i j, c i j = c j i) (hc₁ : 0 < c₁) (hvw : ∀ j, v j ≤ w j)
    (hwv : ∀ j, c₁ * w j ≤ v j) (J : Finset ι) :
    ∑ i, (∑ j ∈ J, c i j / v j * x j) ^ 2 / w i ≤ R ^ 2 / c₁ * ∑ j, x j ^ 2 / w j := by
  have hw : ∀ j, 0 ≤ w j := fun j => (hv j).trans (hvw j)
  have hrow : ∀ i, ∑ j, |c i j| ≤ R * v i := fun i => by
    simpa only [hsymm i] using hc i
  have h1 : ∀ i, (∑ j ∈ J, c i j / v j * x j) ^ 2 / w i ≤
      R * ∑ j, |c i j| * (x j ^ 2 / v j ^ 2) := by
    intro i
    have hS : 0 ≤ ∑ j, |c i j| * (x j ^ 2 / v j ^ 2) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by positivity)
    have hcs : (∑ j ∈ J, c i j / v j * x j) ^ 2 ≤
        (∑ j ∈ J, |c i j|) * ∑ j ∈ J, |c i j| * (x j ^ 2 / v j ^ 2) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => abs_nonneg _)
        (fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)) fun j _ => le_of_eq ?_
      rw [← mul_assoc, abs_mul_abs_self, mul_pow, div_pow]; ring
    have hcs' : (∑ j ∈ J, c i j / v j * x j) ^ 2 ≤
        R * v i * ∑ j, |c i j| * (x j ^ 2 / v j ^ 2) := by
      refine hcs.trans (mul_le_mul ?_ ?_ ?_ (mul_nonneg hR (hv i)))
      · exact (Finset.sum_le_univ_sum_of_nonneg fun j => abs_nonneg _).trans (hrow i)
      · exact Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (abs_nonneg _) (by positivity)
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by positivity)
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, div_zero]; exact mul_nonneg hR hS
    · rw [div_le_iff₀ h]
      refine hcs'.trans ?_
      calc R * v i * ∑ j, |c i j| * (x j ^ 2 / v j ^ 2) ≤
            R * w i * ∑ j, |c i j| * (x j ^ 2 / v j ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvw i) hR) hS
        _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  rcases (hv j).eq_or_lt with h | h
  · rw [← h]
    have : 0 ≤ R ^ 2 / c₁ * (x j ^ 2 / w j) :=
      mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (hw j))
    simpa using this
  · have hwj : 0 < w j := h.trans_le (hvw j)
    calc R * ((∑ i, |c i j|) * (x j ^ 2 / v j ^ 2)) ≤ R * (R * v j * (x j ^ 2 / v j ^ 2)) := by
          gcongr; exact hc j
      _ = R ^ 2 * x j ^ 2 * (1 / v j) := by field_simp
      _ ≤ R ^ 2 * x j ^ 2 * (1 / (c₁ * w j)) := by
          gcongr; exact hwv j
      _ = _ := by field_simp

end CriticalMixing.HardCoreUpper.Rounds
