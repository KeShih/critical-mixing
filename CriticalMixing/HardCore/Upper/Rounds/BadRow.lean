import CriticalMixing.HardCore.Upper.Rounds.Record

/-!
# The cost at exceptional rows (Proposition 7.4)

`record_bound` is the estimate at one record: everything is charged to the divergence `D_Y` except the
terms where the failure event does not occur although the query is exceptional. `badRowCost` averages
over the record and bounds these terms through `thin_le`, which exchanges the order of conditioning.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The scales in the last display of Section 7.4. -/
theorem round_scales {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    t ^ (3 / 2 : ℝ) / rt t ≤ (del t)⁻¹ / √t ∧
    (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 ≤ (del t)⁻¹ ^ 3 / √t ∧
    √t * (1 / rt t) ≤ (del t)⁻¹ / √t ∧
    Real.exp (-t ^ (-1 / 4 : ℝ)) / rt t ≤ 2 * (del t)⁻¹ / √t ∧ 1 ≤ (del t)⁻¹ / √t := by
  have hd := del_pos h0 h1
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 h1
  have hss : √t * √t = t := Real.mul_self_sqrt h0.le
  have hE := one_le_del_inv h0 h1
  have h32 : t ^ (3 / 2 : ℝ) = t * √t := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add h0]; norm_num
  have hinv : 1 ≤ 1 / √t := by rw [le_div_iff₀ hs, one_mul]; exact hs1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h32, rt]
    calc t * √t / (t * del t) = (del t)⁻¹ * √t := by field_simp
      _ ≤ (del t)⁻¹ * (1 / √t) := mul_le_mul_of_nonneg_left (hs1.trans hinv) (by positivity)
      _ = _ := by ring
  · rw [h32, rt]
    calc (t * √t) ^ 2 / (t * del t) ^ 3 = (del t)⁻¹ ^ 3 * 1 := by
          rw [mul_pow, pow_two √t, hss]; field_simp
      _ ≤ (del t)⁻¹ ^ 3 * (1 / √t) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  · refine le_of_eq ?_
    rw [rt]
    nth_rewrite 2 [← hss]
    field_simp
  · have hx : (0 : ℝ) < t ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
    have h2 : (t ^ (-1 / 4 : ℝ)) ^ 2 = 1 / √t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, Real.sqrt_eq_rpow, one_div,
        ← Real.rpow_neg h0.le]
      norm_num
    have h3 : Real.exp (-t ^ (-1 / 4 : ℝ)) ≤ 2 * √t := by
      have := Real.pow_div_factorial_le_exp _ hx.le 2
      rw [h2] at this
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) this
      simp [Nat.factorial]; ring
    rw [rt]
    calc Real.exp (-t ^ (-1 / 4 : ℝ)) / (t * del t) ≤ 2 * √t / (t * del t) := by gcongr
      _ = _ := by nth_rewrite 2 [← hss]; field_simp
  · calc (1 : ℝ) ≤ (del t)⁻¹ * (1 / √t) := one_le_mul_of_one_le_of_one_le hE hinv
      _ = _ := by ring

section OneRecord

variable {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} {ν : (V → Bool) → ℝ} {r B C c₁ : ℝ}

theorem small_lam_le (hS : Sys G d lam 1) (hr : 0 ≤ r) {Y : Rec V}
    (hF : PostFacts G lam ν r B C c₁ Y) : ∑ i, small B ν (hc G lam) r Y i ^ 2 / lam i ≤
      C / r * kl (post ν r Y) (post (hc G lam) r Y) := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hF.small_sq
  by_cases hi : act G lam r Y i = 0
  · rw [hF.small_free i hi, hi]; simp
  · exact div_le_div_of_nonneg_left (sq_nonneg _)
      (((act_sys hS r Y).nonneg i).lt_of_ne (Ne.symm hi)) (act_le hS hr Y i)

/-- The expected weighted square of the small part after the second round. -/
theorem fresh_small_le (hS : Sys G d lam 1) (hν : IsLaw ν)
    (hμs : ∀ X, hc G lam X = 0 → ν X = 0) (hr : 0 < r) (hC : 0 < C) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (hF : ∀ Y, Good ν Y → PostFacts G lam ν r B C c₁ Y) {Y : Rec V}
    (hY : Good ν Y) :
    ∑ i, fresh ν r θ Y (fun X B' => small B ν (hc G lam) r (Y.add X B') i ^ 2 / lam i) ≤
      C / r * kl (post ν r Y) (post (hc G lam) r Y) := by
  rw [← fresh_sum]
  refine (fresh_mono hν.nonneg h0 h1 hY fun X hX B' _ =>
    small_lam_le hS hr.le (hF _ (good_of_post hX B'))).trans ?_
  rw [fresh_mul]
  exact mul_le_mul_of_nonneg_left (fresh_kl_le (hc_isLaw G hS.nonneg) hν hμs h0 h1 hY)
    (by positivity)

theorem fresh_big_le (hS : Sys G d lam 1) (hν : IsLaw ν)
    (hμs : ∀ X, hc G lam X = 0 → ν X = 0) (hC : 0 < C) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (hF : ∀ Y, Good ν Y → PostFacts G lam ν r B C c₁ Y) {Y : Rec V}
    (hY : Good ν Y) :
    ∑ i, fresh ν r θ Y (fun X B' => |big B ν (hc G lam) r (Y.add X B') i|) ≤
      C * kl (post ν r Y) (post (hc G lam) r Y) := by
  rw [← fresh_sum]
  refine (fresh_mono hν.nonneg h0 h1 hY fun X hX B' _ =>
    (hF _ (good_of_post hX B')).big_abs).trans ?_
  rw [fresh_mul]
  exact mul_le_mul_of_nonneg_left (fresh_kl_le (hc_isLaw G hS.nonneg) hν hμs h0 h1 hY) hC.le

end OneRecord

/-- The final bookkeeping of constants. -/
theorem total_scale {t CL Ka CO CS C L : ℝ} {AO : ℕ} (h0 : 0 < t) (h1 : t ≤ 1) (hCL : 0 < CL)
    (hKa : 0 < Ka) (hCO : 0 < CO) (hCS : 0 < CS) (hC : 0 < C) (hL : 0 < L) :
    CL + Ka * (del t)⁻¹ ^ 24 * (CO * (del t)⁻¹ ^ AO / √t + 30 * (del t)⁻¹ ^ 1004 *
        (2 * L * (CS * t ^ (3 / 2 : ℝ) / rt t + C) +
          3 * (CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 + √t * (C / rt t)))) +
      3 * Ka * (del t)⁻¹ ^ 24 * (30 * (del t)⁻¹ ^ 1004) *
        (Real.exp (-t ^ (-1 / 4 : ℝ)) * (C / rt t)) ≤
      (CL + Ka * CO + 30 * Ka * (2 * L + 3) * (CS + C) + 180 * Ka * C) *
        (del t)⁻¹ ^ (AO + 1031) / √t := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := round_scales h0 h1
  have hE := one_le_del_inv h0 h1
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  set E := (del t)⁻¹ with hEd
  have hE0 : 0 < E := by linarith
  have hpow : ∀ {a b : ℕ}, a ≤ b → E ^ a ≤ E ^ b := fun h => pow_le_pow_right₀ hE h
  have hE3 : E / √t ≤ E ^ 3 / √t := by
    refine div_le_div_of_nonneg_right ?_ hs.le
    simpa using hpow (show 1 ≤ 3 by norm_num)
  -- the bracket of the non-costly queries
  have b1 : CS * t ^ (3 / 2 : ℝ) / rt t ≤ CS * (E ^ 3 / √t) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (k1.trans hE3) hCS.le
  have b2 : C ≤ C * (E ^ 3 / √t) := le_mul_of_one_le_right hC.le (k5.trans hE3)
  have b3 : CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 ≤ CS * (E ^ 3 / √t) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left k2 hCS.le
  have b4 : √t * (C / rt t) ≤ C * (E ^ 3 / √t) := by
    calc √t * (C / rt t) = C * (√t * (1 / rt t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (k3.trans hE3) hC.le
  have b5 : 2 * L * (CS * t ^ (3 / 2 : ℝ) / rt t + C) +
      3 * (CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 + √t * (C / rt t)) ≤
      (2 * L + 3) * (CS + C) * (E ^ 3 / √t) := by
    have := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity : 0 ≤ 2 * L)
    linarith
  have b6 : Real.exp (-t ^ (-1 / 4 : ℝ)) * (C / rt t) ≤ 2 * C * (E / √t) := by
    calc _ = C * (Real.exp (-t ^ (-1 / 4 : ℝ)) / rt t) := by ring
      _ ≤ C * (2 * E / √t) := mul_le_mul_of_nonneg_left k4 hC.le
      _ = _ := by ring
  -- the four summands
  have s1 : CL ≤ CL * (E ^ (AO + 1031) / √t) := by
    refine le_mul_of_one_le_right hCL.le (k5.trans (div_le_div_of_nonneg_right ?_ hs.le))
    simpa using hpow (show 1 ≤ AO + 1031 by omega)
  have s2 : Ka * E ^ 24 * (CO * E ^ AO / √t) ≤ Ka * CO * (E ^ (AO + 1031) / √t) := by
    calc _ = Ka * CO * (E ^ (24 + AO) / √t) := by rw [pow_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) (by positivity)
        exact hpow (by omega)
  have s3 : Ka * E ^ 24 * (30 * E ^ 1004 * ((2 * L + 3) * (CS + C) * (E ^ 3 / √t))) ≤
      30 * Ka * (2 * L + 3) * (CS + C) * (E ^ (AO + 1031) / √t) := by
    calc _ = 30 * Ka * (2 * L + 3) * (CS + C) * (E ^ (24 + 1004 + 3) / √t) := by
          rw [pow_add, pow_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) (by positivity)
        exact hpow (by omega)
  have s4 : 3 * Ka * E ^ 24 * (30 * E ^ 1004) * (2 * C * (E / √t)) ≤
      180 * Ka * C * (E ^ (AO + 1031) / √t) := by
    calc _ = 180 * Ka * C * (E ^ (24 + 1004 + 1) / √t) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hs.le) (by positivity)
        exact hpow (by omega)
  have m3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b5
    (by positivity : 0 ≤ 30 * E ^ 1004)) (by positivity : 0 ≤ Ka * E ^ 24)
  have m4 := mul_le_mul_of_nonneg_left b6
    (by positivity : 0 ≤ 3 * Ka * E ^ 24 * (30 * E ^ 1004))
  have etot : (CL + Ka * CO + 30 * Ka * (2 * L + 3) * (CS + C) + 180 * Ka * C) *
      E ^ (AO + 1031) / √t = CL * (E ^ (AO + 1031) / √t) + Ka * CO * (E ^ (AO + 1031) / √t) +
        30 * Ka * (2 * L + 3) * (CS + C) * (E ^ (AO + 1031) / √t) +
          180 * Ka * C * (E ^ (AO + 1031) / √t) := by ring
  rw [etot, mul_add (Ka * E ^ 24)]
  linarith

end CriticalMixing.HardCoreUpper.Rounds
