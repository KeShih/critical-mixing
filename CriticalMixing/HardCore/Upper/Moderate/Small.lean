import CriticalMixing.HardCore.Upper.Influence.Scales

/-!
# The size conditions for small `t`

All error terms of Section 8 of the blueprint for `d ≤ δ ^ (-2)`, with the density `θ = t ^ (3/2)`.
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper.Moderate

/-- The conditions on the integer parameters and on the error terms. The constant `c` is that of
`CoinDeviation`, and `c₁ δ ^ 160` is the loss at a failure of the local test. -/
structure Small (c c₁ t : ℝ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ 1
  del_le : del t ≤ 1 / 2000
  m_pos : 0 < mB t
  j_pos : 1 ≤ jB t
  range : (1 - 2 * del t) * mB t ≤ ((mB t - jB t : ℕ) : ℝ)
  coef : ∀ d : ℕ, (d : ℝ) ≤ (del t)⁻¹ ^ 2 → 63 * d / (jB t * mB t) ≤ √t
  score : ∀ d : ℕ, (d : ℝ) ≤ (del t)⁻¹ ^ 2 → 63 * d / jB t ≤ 126 * t * (del t)⁻¹ ^ 1004
  col : (lB t : ℝ) * JB t ≤ 20 * (del t)⁻¹ ^ 1004
  dev : ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ (del t)⁻¹ ^ 2 →
    2 * Real.exp (-(c * (del t * t ^ (3 / 2 : ℝ) * mB t) ^ 2 / (63 * d / jB t *
      (t ^ (3 / 2 : ℝ) * (9 / 4 * d * mB t) + del t * t ^ (3 / 2 : ℝ) * mB t)))) ≤ √t / 4
  lose : ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ (del t)⁻¹ ^ 2 →
    9 / 4 * d * (mB t * ((KB t + 1) * ((d + 2) * t ^ (3 / 2 : ℝ)) / del t ^ 220)) / del t ≤ √t / 4
  good : 3 * al t / (c₁ * del t ^ 160 * del t ^ 220) ≤ del t

theorem three_halves {t : ℝ} (h0 : 0 < t) : t ^ (3 / 2 : ℝ) = t * √t := by
  rw [Real.sqrt_eq_rpow]
  nth_rewrite 2 [← Real.rpow_one t]
  rw [← Real.rpow_add h0]; norm_num

theorem exists_small_sizes {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → Small c c₁ t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and (small_and (del_le_of_small (show (0 : ℝ) < 1 / 2000 by norm_num))
      (small_and al_ge (le_mB 1 one_pos))) (small_and
      (small_and (rpow_mul_del_inv_pow_le 2003 (show (0 : ℝ) < 3 / 2 by norm_num)
        (show (0 : ℝ) < 1 / 252 by norm_num))
        (rpow_mul_del_inv_pow_le 2007 (show (0 : ℝ) < 1 / 4 by norm_num)
          (show (0 : ℝ) < min (c / 756) (1 / 48) by positivity)))
      (small_and lB_mul_JB_le (del_le_of_small (show (0 : ℝ) < c₁ / 3 by positivity))))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨⟨hδ2, hal, hm1⟩, ⟨hp1, hp2⟩, hcol, hδ3⟩ := h3 t h0 hT
  have ht1 := hT.trans h2
  have hδ := del_pos h0 ht1
  set δ := del t with hδdef
  set x := δ⁻¹ with hx
  have hx1 : 1 ≤ x := one_le_del_inv h0 ht1
  have hxδ : x * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have hpow : ∀ n : ℕ, x ^ n * δ ^ n = 1 := fun n => by rw [← mul_pow, hxδ, one_pow]
  set M : ℝ := (mB t : ℝ) with hM
  rw [one_mul, pow_one] at hm1
  have hδM : 1 ≤ δ * M := by
    have := mul_le_mul_of_nonneg_left hm1 hδ.le
    rwa [mul_comm δ x, hxδ] at this
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hm1
  have hj1 : δ * M ≤ jB t := le_jB t
  have hj2 : (jB t : ℝ) ≤ 2 * δ * M := by
    have : (jB t : ℝ) < δ * M + 1 := jB_lt h0 ht1
    linarith
  have hj0 : (0 : ℝ) < jB t := by linarith
  have hjm : jB t ≤ mB t := by
    have : (jB t : ℝ) ≤ (mB t : ℝ) := hj2.trans (by nlinarith)
    exact_mod_cast this
  have hMi : 1 / M ≤ 2 * t * x ^ 1000 := by
    rw [div_le_iff₀ hM0]
    have h4 : δ ^ 1000 ≤ 2 * (t * M) := by
      have : δ ^ 1000 / 2 ≤ t * M := hal
      linarith
    calc (1 : ℝ) = x ^ 1000 * δ ^ 1000 := (hpow 1000).symm
      _ ≤ x ^ 1000 * (2 * (t * M)) := by gcongr
      _ = _ := by ring
  have htM : t * M ≤ δ ^ 1000 := al_le h0 ht1
  have hji : 1 / (jB t : ℝ) ≤ x * (1 / M) := by
    rw [hx, inv_mul_eq_div, div_div, mul_comm M δ]
    exact one_div_le_one_div_of_le (by positivity) hj1
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  have hst : √t * √t = t := Real.mul_self_sqrt h0.le
  have hscore : ∀ d : ℕ, (d : ℝ) ≤ x ^ 2 → 63 * d / jB t ≤ 126 * t * x ^ 1003 := fun d hd => by
    calc 63 * d / jB t = 63 * d * (1 / (jB t : ℝ)) := by ring
      _ ≤ 63 * x ^ 2 * (x * (2 * t * x ^ 1000)) := by
          gcongr
          exact hji.trans (by gcongr)
      _ = _ := by ring
  have h32 : t ^ (3 / 2 : ℝ) = t * √t := three_halves h0
  have hd0 : ∀ d : ℕ, 2 ≤ d → (2 : ℝ) ≤ d := fun d hd => by exact_mod_cast hd
  have hq : (0 : ℝ) < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hq2 : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = √t := by
    rw [← Real.rpow_add h0, Real.sqrt_eq_rpow]; norm_num
  refine ⟨h0, ht1, hδ2, by exact_mod_cast (show (0 : ℝ) < (mB t : ℝ) from hM0), by exact_mod_cast hδM.trans hj1, ?_, ?_, ?_, hcol,
    ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hjm]; linarith
  · intro d hd
    calc 63 * d / (jB t * M) = 63 * d / jB t * (1 / M) := by field_simp
      _ ≤ 126 * t * x ^ 1003 * (2 * t * x ^ 1000) := by
          gcongr
          exact hscore d hd
      _ = 252 * (t ^ (3 / 2 : ℝ) * x ^ 2003) * √t := by
          rw [h32]
          have : t * t = t * √t * √t := by rw [mul_assoc, hst]
          calc _ = 252 * x ^ 2003 * (t * t) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ 252 * (1 / 252) * √t := by gcongr
      _ = √t := by ring
  · intro d hd
    refine (hscore d hd).trans ?_
    gcongr
    norm_num
  · intro d hd hd'
    have hdR := hd0 d hd
    have hθ : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
    set θ := t ^ (3 / 2 : ℝ) with hθdef
    -- the exponent is at least `t ^ (-1/4)`
    have h4 : (t ^ (1 / 4 : ℝ))⁻¹ ≤ c * (δ * θ * M) ^ 2 /
        (63 * d / jB t * (θ * (9 / 4 * d * M) + δ * θ * M)) := by
      have e1 : c * (δ * θ * M) ^ 2 / (63 * d / jB t * (θ * (9 / 4 * d * M) + δ * θ * M)) =
          c * (δ ^ 2 * θ * M * jB t) / (63 * d * (9 / 4 * d + δ)) := by field_simp
      rw [e1]
      have h5 : 63 * (d : ℝ) * (9 / 4 * d + δ) ≤ 189 * x ^ 4 := by
        calc 63 * (d : ℝ) * (9 / 4 * d + δ) ≤ 63 * d * (3 * d) := by gcongr; linarith
          _ = 189 * (d * d) := by ring
          _ ≤ 189 * (x ^ 2 * x ^ 2) := by gcongr
          _ = _ := by ring
      have h6 : δ ^ 2 * θ * M * (δ * M) ≤ δ ^ 2 * θ * M * jB t := by gcongr
      have h7 : δ ^ 2000 * √t ≤ 4 * (θ * M ^ 2) * t := by
        have h8 : δ ^ 1000 / 2 ≤ t * M := hal
        have h9 : (δ ^ 1000 / 2) ^ 2 ≤ (t * M) ^ 2 := by gcongr
        calc δ ^ 2000 * √t = 4 * (δ ^ 1000 / 2) ^ 2 * √t := by ring
          _ ≤ 4 * (t * M) ^ 2 * √t := by gcongr
          _ = _ := by rw [h32]; ring
      have h10 : t ^ (1 / 4 : ℝ) * x ^ 2007 ≤ c / 756 := hp2.trans (min_le_left _ _)
      have h11 : t ^ (1 / 4 : ℝ) ≤ c / 756 * δ ^ 2007 := by
        calc t ^ (1 / 4 : ℝ) = t ^ (1 / 4 : ℝ) * x ^ 2007 * δ ^ 2007 := by
              rw [mul_assoc, hpow, mul_one]
          _ ≤ _ := by gcongr
      have h12 : 0 < 63 * (d : ℝ) * (9 / 4 * d + δ) := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hq h12, one_mul]
      refine h5.trans ?_
      -- multiply by `t δ ^ 4`
      have h13 : 0 < t * δ ^ 4 := by positivity
      refine le_of_mul_le_mul_right ?_ h13
      have h14 : 189 * x ^ 4 * (t * δ ^ 4) = 189 * t := by
        calc _ = 189 * t * (x ^ 4 * δ ^ 4) := by ring
          _ = _ := by rw [hpow, mul_one]
      rw [h14]
      have h15 : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * √t = t := by rw [hq2, hst]
      calc 189 * t = 189 * (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * √t) := by rw [h15]
        _ ≤ 189 * (c / 756 * δ ^ 2007 * t ^ (1 / 4 : ℝ) * √t) := by gcongr
        _ = c / 4 * δ ^ 7 * t ^ (1 / 4 : ℝ) * (δ ^ 2000 * √t) := by ring
        _ ≤ c / 4 * δ ^ 7 * t ^ (1 / 4 : ℝ) * (4 * (θ * M ^ 2) * t) := by gcongr
        _ = c * (δ ^ 2 * θ * M * (δ * M)) * t ^ (1 / 4 : ℝ) * (t * δ ^ 4) := by ring
        _ ≤ c * (δ ^ 2 * θ * M * jB t) * t ^ (1 / 4 : ℝ) * (t * δ ^ 4) := by gcongr
    set y := (t ^ (1 / 4 : ℝ))⁻¹ with hy
    have hy0 : 0 < y := inv_pos.2 hq
    have h5 : Real.exp (-(c * (δ * θ * M) ^ 2 /
        (63 * d / jB t * (θ * (9 / 4 * d * M) + δ * θ * M)))) ≤ Real.exp (-y) :=
      Real.exp_le_exp.2 (neg_le_neg h4)
    have h6 : Real.exp (-y) ≤ 6 * (t ^ (1 / 4 : ℝ)) ^ 3 := by
      have h7 := Real.pow_div_factorial_le_exp y hy0.le 3
      have h8 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h8] at h7
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) h7
      rw [hy, inv_pow]
      field_simp
    have h7 : t ^ (1 / 4 : ℝ) ≤ 1 / 48 := by
      have h8 : t ^ (1 / 4 : ℝ) * 1 ≤ t ^ (1 / 4 : ℝ) * x ^ 2007 := by
        gcongr; exact one_le_pow₀ hx1
      rw [mul_one] at h8
      exact h8.trans (hp2.trans (min_le_right _ _))
    calc _ ≤ 2 * (6 * (t ^ (1 / 4 : ℝ)) ^ 3) := by gcongr; exact h5.trans h6
      _ = 12 * t ^ (1 / 4 : ℝ) * (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 12 * (1 / 48) * √t := by rw [hq2]; gcongr
      _ = √t / 4 := by ring
  · intro d hd hd'
    have hdR := hd0 d hd
    have hK : (KB t : ℝ) + 1 ≤ 3 * x ^ 100 := by
      have h4 : (KB t : ℝ) ≤ 2 * x ^ 100 := KB_le h0 ht1
      have h5 : 1 ≤ x ^ 100 := one_le_pow₀ hx1
      linarith
    have h4 : (d : ℝ) * (d + 2) ≤ 2 * x ^ 4 := by
      calc (d : ℝ) * (d + 2) ≤ d * (2 * d) := by gcongr; linarith
        _ = 2 * (d * d) := by ring
        _ ≤ 2 * (x ^ 2 * x ^ 2) := by gcongr
        _ = _ := by ring
    have e1 : 9 / 4 * d * (M * ((KB t + 1) * ((d + 2) * t ^ (3 / 2 : ℝ)) / δ ^ 220)) / δ =
        9 / 4 * (d * (d + 2)) * (KB t + 1) * (t * M) * x ^ 221 * √t := by
      rw [h32, hx, inv_pow]; field_simp
    rw [e1]
    calc _ ≤ 9 / 4 * (2 * x ^ 4) * (3 * x ^ 100) * δ ^ 1000 * x ^ 221 * √t := by gcongr
      _ = 27 / 2 * (x ^ 325 * δ ^ 325) * δ ^ 675 * √t := by ring
      _ ≤ 27 / 2 * 1 * δ ^ 1 * √t := by
          rw [hpow]
          have : δ ^ 675 ≤ δ ^ 1 :=
            pow_le_pow_of_le_one hδ.le (by linarith) (by norm_num)
          gcongr
      _ ≤ 27 / 2 * 1 * (1 / 2000) ^ 1 * √t := by gcongr
      _ ≤ √t / 4 := by linarith
  · have h4 : al t ≤ δ ^ 1000 := htM
    rw [div_le_iff₀ (by positivity)]
    calc 3 * al t ≤ 3 * δ ^ 1000 := by gcongr
      _ = 3 * (δ * (δ ^ 618 * δ)) * δ ^ 380 := by ring
      _ ≤ 3 * (δ * (1 * (c₁ / 3))) * δ ^ 380 := by
          have : δ ^ 618 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
          gcongr
      _ = _ := by ring

end CriticalMixing.HardCoreUpper.Moderate
