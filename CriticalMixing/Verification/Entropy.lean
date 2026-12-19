import CriticalMixing.Verification.Refresh

/-! An initial entropy estimate for vertex-dependent activities after every site has been updated. -/
noncomputable section
open CriticalMixing CriticalMixing.HardCoreUpper Finset
open scoped Classical ENNReal
namespace MixingAudit
variable {n Δ : ℕ} {G : Graph n} {ℓ : Fin n → ℝ}

theorem vector_dissipation : GeneralDissipation := generalDissipation

theorem good_start (hn4 : (4 : ℝ) ≤ n) (hl : ∀ v, 0 ≤ ℓ v) (hu : ∀ v, ℓ v ≤ 8)
    {x : State n} (hx : hcW G ℓ x ≠ 0) (hgood : Good ℓ x) :
    4 * kl (Pi.single x 1) (gibbs (hcW G ℓ)) ≤ (n : ℝ)^5 := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hw := hcWeightOK G hl
  have hx0 := lt_of_le_of_ne (hw.nonneg x) hx.symm
  have hn1 : 1 ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hlow : (1 / (n : ℝ)^4)^n ≤ hcW G ℓ x := by
    rw [hcW]
    split_ifs with h
    · have hy : ∀ v ∈ univ, 1 / (n : ℝ)^4 ≤ (if x v = true then ℓ v else 1) := by
        intro v _
        split_ifs with h'
        · exact hgood _ h'
        · exact (div_le_one (by positivity)).2 hn1
      simpa using Finset.prod_le_prod₀ (fun v _ => by positivity) hy
    · exact absurd (by simp [hcW,h]) hx
  have hup : ∑ y, hcW G ℓ y ≤ 16 ^ n := by
    have h1 : ∀ y ∈ univ, hcW G ℓ y ≤ 8 ^ n := by
      intro y _
      rw [hcW]
      split_ifs
      · have h : ∀ v ∈ univ, (if y v = true then ℓ v else 1) ≤ 8 := by
          intro v _; split_ifs <;> first | exact hu v | norm_num
        have h0 : ∀ v ∈ univ, 0 ≤ (if y v = true then ℓ v else 1) := by
          intro v _; split_ifs <;> first | exact hl v | norm_num
        simpa using Finset.prod_le_prod₀ h0 h
      · positivity
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have h2 : (∑ y, hcW G ℓ y) / hcW G ℓ x ≤ (16 * (n : ℝ)^4)^n := by
    rw [div_le_iff₀ hx0]
    refine hup.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
    rw [← mul_pow]; congr 1; field_simp
  rw [kl_single]
  have h3 := Real.log_le_log (div_pos hw.pos hx0) h2
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
  have h4 : Real.log 16 ≤ 2 * Real.log n := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_le_log (by norm_num) hn4]
  have h5 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have h6 : (4 : ℝ)^3 ≤ (n : ℝ)^3 := by gcongr
  push_cast at h3
  nlinarith [mul_le_mul_of_nonneg_left h4 hn0.le, mul_le_mul_of_nonneg_left h5 hn0.le,
    mul_le_mul_of_nonneg_left h6 (sq_nonneg (n : ℝ))]

theorem rescale {H N : ℝ} :
    min 1 √(4 * H / N) ≤ 2 * min 1 √(H / N) := by
  rcases le_total 1 √(H / N) with h|h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]

end MixingAudit
