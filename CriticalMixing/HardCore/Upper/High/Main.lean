import CriticalMixing.HardCore.Upper.High.Blue

/-!
# The scores at high degree

`highScores` is Section 9 of the paper: the scores and tests for `d > δ ^ (-2)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Rounds (avg avg_mono)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {t : ℝ}

/-- The activities of the conditional law are at most `e^{-r} λ_c`. -/
theorem sys_act {lam : V → ℝ} {r : ℝ} (hS : Sys G d lam 1) (Y : Rec V) :
    Sys G d (act G lam r Y) (Real.exp (-r)) where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg v := by
    unfold act
    split_ifs <;> [exact le_rfl; exact mul_nonneg (hS.nonneg v) (Real.exp_pos _).le]
  le v := by
    have h1 := hS.le_lamC v
    have h2 := lamC_pos hS.two_le
    unfold act
    split_ifs
    · positivity
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem testFamily_mono {Ω : V → Ord V → ℝ} {ℓ : V → ℝ} {C C' : ℝ} {A M : ℕ}
    {ρ : St V → Fin M → ℝ} {c : St V → Fin M → V → ℝ} (h : TestFamily G d Ω t ℓ C A ρ c)
    (hC : C ≤ C') (hδ : 0 < del t) : TestFamily G d Ω t ℓ C' A ρ c where
  rho_nonneg := h.rho_nonneg
  rho_sum := h.rho_sum
  c_nonneg := h.c_nonneg
  c_free := h.c_free
  c_le := h.c_le
  c_sum Q k := (h.c_sum Q k).trans (by gcongr)
  column z := (h.column z).trans (by gcongr)

theorem rpow_three_half (h0 : 0 < t) : t ^ (3 / 2 : ℝ) = t * √t := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one]

/-- The scale estimates for the tests and for the blue score. -/
theorem blue_scales {κ : ℝ} (hκ : 0 < κ) : ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ T →
    (mB t : ℝ)⁻¹ ≤ √t ∧ 1 / (del t * mB t) ≤ 2 * t * (del t)⁻¹ ^ 1004 ∧
      2 * t ^ (3 / 2 : ℝ) * mB t ≤ del t ∧
      2 * Real.exp (-(κ * (del t ^ 3 * t ^ (3 / 2 : ℝ) * (mB t : ℝ) ^ 2))) ≤ √t / 2 := by
  obtain ⟨T, h1, h2, h3⟩ := small_and al_ge (small_and
    (rpow_mul_del_inv_pow_le 1000 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num))
    (rpow_mul_del_inv_pow_le 4006 (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < κ ^ 2 / 128 by positivity)))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨hα, e1, e2⟩ := h3 t h0 hT
  have ht1 := hT.trans h2
  have hδ := del_pos h0 ht1
  have hδ1 := del_le_one h0 ht1
  rw [← Real.sqrt_eq_rpow] at e1 e2
  set δ := del t with hδd
  set s := √t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h0
  have hs2 : s * s = t := Real.mul_self_sqrt h0.le
  have hp : (0 : ℝ) < δ ^ 1000 := by positivity
  have hα0 : 0 < al t := by linarith
  have hm0 : (0 : ℝ) < mB t := by exact_mod_cast mB_pos_of_al hα0
  have hαm : al t = t * mB t := rfl
  have hinv : ∀ n : ℕ, (δ⁻¹) ^ n * δ ^ n = 1 := fun n => by
    rw [← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow]
  have hm1 : δ ^ 1000 / 2 ≤ t * mB t := hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_le_comm₀ hm0 hs0]
    refine le_of_mul_le_mul_left ?_ h0
    refine le_trans ?_ hm1
    have h4 : t * s⁻¹ = s := by rw [← hs2]; field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right e1 hp.le
    rw [mul_assoc, hinv, mul_one] at h5
    linarith
  · rw [div_le_iff₀ (mul_pos hδ hm0)]
    have h4 : δ ^ 1001 ≤ 2 * t * (δ * mB t) := by
      have := mul_le_mul_of_nonneg_left hm1 hδ.le
      rw [show (1001 : ℕ) = 1000 + 1 from rfl, pow_succ]
      linarith
    have h5 : δ ^ 1004 ≤ δ ^ 1001 := del_pow_le_del_pow h0 ht1 (by norm_num)
    calc (1 : ℝ) = (δ⁻¹) ^ 1004 * δ ^ 1004 := (hinv 1004).symm
      _ ≤ (δ⁻¹) ^ 1004 * (2 * t * (δ * mB t)) :=
          mul_le_mul_of_nonneg_left (h5.trans h4) (by positivity)
      _ = _ := by ring
  · rw [rpow_three_half h0]
    have h4 := al_le h0 ht1
    have h5 : δ ^ 1000 ≤ δ := by
      calc δ ^ 1000 ≤ δ ^ 1 := del_pow_le_del_pow h0 ht1 (by norm_num)
        _ = δ := pow_one _
    have h6 : s ≤ 1 / 2 := by
      have h7 : 1 ≤ (δ⁻¹) ^ 1000 := one_le_pow₀ (one_le_del_inv h0 ht1)
      nlinarith
    calc 2 * (t * s) * mB t = 2 * s * al t := by rw [hαm]; ring
      _ ≤ 1 * δ := mul_le_mul (by linarith) (h4.trans h5) hα0.le (by norm_num)
      _ = δ := one_mul _
  · set y := κ * (δ ^ 3 * t ^ (3 / 2 : ℝ) * (mB t : ℝ) ^ 2) with hy
    have hylow : κ * δ ^ 2003 / 4 ≤ y * s := by
      have h4 : y * s = κ * δ ^ 3 * al t ^ 2 := by
        rw [hy, rpow_three_half h0, hαm]
        calc κ * (δ ^ 3 * (t * s) * (mB t : ℝ) ^ 2) * s = κ * δ ^ 3 * (t * (s * s) * (mB t : ℝ) ^ 2) := by
              ring
          _ = _ := by rw [hs2]; ring
      rw [h4]
      have h5 : (δ ^ 1000 / 2) ^ 2 ≤ al t ^ 2 := pow_le_pow_left₀ (by positivity) hα 2
      calc κ * δ ^ 2003 / 4 = κ * δ ^ 3 * (δ ^ 1000 / 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
    have hy0 : 0 < y := by rw [hy]; positivity
    have hexp : Real.exp (-y) ≤ 2 / y ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have := Real.quadratic_le_exp_of_nonneg hy0.le
      linarith
    have hkey : 8 ≤ s * y ^ 2 := by
      have h4 : (κ * δ ^ 2003 / 4) ^ 2 ≤ (y * s) ^ 2 := pow_le_pow_left₀ (by positivity) hylow 2
      have h5 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ δ ^ 4006 by positivity)
      rw [mul_assoc, hinv, mul_one] at h5
      have h6 : (κ * δ ^ 2003 / 4) ^ 2 = κ ^ 2 / 128 * δ ^ 4006 * 8 := by ring
      have h7 : s * 8 ≤ s * (s * y ^ 2) := by
        calc s * 8 ≤ κ ^ 2 / 128 * δ ^ 4006 * 8 := by linarith
          _ ≤ (y * s) ^ 2 := by rw [← h6]; exact h4
          _ = _ := by ring
      exact le_of_mul_le_mul_left h7 hs0
    calc 2 * Real.exp (-y) ≤ 2 * (2 / y ^ 2) := by linarith
      _ ≤ s / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          linarith

/-- The mean of the hit mass exceeds the threshold by `δ θ m`. -/
theorem mean_arith {δ θ a D M N t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2000) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (ha : a = 1 + 1 / D) (hD : 1 / D ≤ δ) (hD0 : 0 ≤ 1 / D) (ht0 : 0 ≤ t)
    (hN1 : (2 - 11 * δ) * M ≤ N) (hN2 : N ≤ 2 * M) (hθM : 2 * θ * M ≤ δ) :
    2 * (a - 500 * δ) * (1 - t) * θ * M + δ * θ * M ≤
      (θ * N - (θ * N) ^ 2) * (1 - 2 * δ) := by
  set y := θ * M with hy
  have hy0 : 0 ≤ y := mul_nonneg hθ hM
  have hy1 : 2 * y ≤ δ := by rw [hy]; linarith
  have hz1 : (2 - 11 * δ) * y ≤ θ * N := by
    calc _ = θ * ((2 - 11 * δ) * M) := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN1 hθ
  have hz2 : θ * N ≤ δ := by
    calc θ * N ≤ θ * (2 * M) := mul_le_mul_of_nonneg_left hN2 hθ
      _ = 2 * y := by rw [hy]; ring
      _ ≤ δ := hy1
  have hz0 : 0 ≤ θ * N := le_trans (mul_nonneg (by linarith) hy0) hz1
  have h1 : (1 - δ) * (θ * N) ≤ θ * N - (θ * N) ^ 2 := by nlinarith
  have h2 : (1 - δ) * ((2 - 11 * δ) * y) ≤ θ * N - (θ * N) ^ 2 :=
    (mul_le_mul_of_nonneg_left hz1 (by linarith)).trans h1
  have h3 : (2 - 17 * δ) * y ≤ (θ * N - (θ * N) ^ 2) * (1 - 2 * δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    have h4 : 2 - 17 * δ ≤ (1 - δ) * (2 - 11 * δ) * (1 - 2 * δ) := by
      nlinarith [mul_pos hδ hδ, mul_pos (mul_pos hδ hδ) hδ, mul_nonneg hδ.le (sub_nonneg.2 hδ1)]
    calc _ ≤ (1 - δ) * (2 - 11 * δ) * (1 - 2 * δ) * y := mul_le_mul_of_nonneg_right h4 hy0
      _ = _ := by ring
  have h5 : 2 * (a - 500 * δ) * (1 - t) * θ * M ≤ 2 * (a - 500 * δ) * y := by
    have h6 : 0 ≤ 2 * (a - 500 * δ) * y := mul_nonneg (by rw [ha]; linarith) hy0
    calc _ = 2 * (a - 500 * δ) * y * (1 - t) := by rw [hy]; ring
      _ ≤ _ := mul_le_of_le_one_right h6 (by linarith)
  have h6 : 2 * (a - 500 * δ) * y ≤ (2 - 998 * δ) * y :=
    mul_le_mul_of_nonneg_right (by rw [ha]; linarith) hy0
  have h7 : δ * θ * M = δ * y := by rw [hy]; ring
  have h8 : 0 ≤ δ * y := mul_nonneg hδ.le hy0
  rw [h7]
  nlinarith

/-- The exponent in the deviation bound. -/
theorem exponent_arith {c C δ θ M J N : ℝ} (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hM : 0 < M) (hJ : δ * M ≤ J) (hN0 : 0 ≤ N) (hN : N ≤ 2 * M) :
    c / (3 * C) * (δ ^ 3 * θ * M ^ 2) ≤
      c * (δ * θ * M) ^ 2 / (θ * (C / J * N) + C / J * (δ * θ * M)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le (mul_pos hδ hM) hJ
  have hden : 0 < θ * (C / J * N) + C / J * (δ * θ * M) := by positivity
  rw [le_div_iff₀ hden]
  have h1 : θ * (C / J * N) + C / J * (δ * θ * M) ≤ 3 * C * θ * M / J := by
    calc _ = C * θ / J * (N + δ * M) := by ring
      _ ≤ C * θ / J * (3 * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = _ := by ring
  calc _ ≤ c / (3 * C) * (δ ^ 3 * θ * M ^ 2) * (3 * C * θ * M / J) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c * (δ * θ * M) ^ 2 * (δ * M / J) := by field_simp
    _ ≤ c * (δ * θ * M) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hJ0).2 hJ) (by positivity)
    _ = _ := mul_one _

/-- **Section 9 of the paper.** -/
theorem highScores (h1 : TreeComparison) (h2 : WeitzRecursion) (h3 : WalkContraction)
    (h4 : SquaredContraction) (h5 : CoinDeviation) : HighScores := by
  obtain ⟨C, hC, htouch⟩ := exists_touch
  obtain ⟨c, hc0, hdev⟩ := h5
  obtain ⟨T, hT0, hT1, hT⟩ := small_and
    (P := fun t => ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ),
      (del t)⁻¹ ^ 2 < (d : ℝ) → Sys G d ℓ (Real.exp (-rt t)) → ∀ Q : St V, Nontop G Q →
        EQ G d unifOrd t ℓ Q →
          1 - del t ≤ av d (mB t) fun l => if GoodP G t ℓ Q l then (1 : ℝ) else 0)
    (by
      obtain ⟨T, hT0, hT1, hT⟩ := good_mass h1 h2 h3 h4
      exact ⟨T, hT0, hT1, fun t h0 htT V _ _ G d ℓ => hT V G d ℓ t h0 htT⟩)
    (small_and mass_scales (small_and (blue_scales (show 0 < c / (3 * C) by positivity)) lB_mul_JB_le))
  refine ⟨80 + 2 * C, T, 1004, by positivity, hT0, ?_⟩
  intro V _ _ G d lam Ω t h0 htT hS hΩ hdδ
  obtain rfl : Ω = unifOrd := by
    rcases hΩ with h | h
    · exact absurd h.1 (not_le.2 hdδ)
    · exact h.2
  obtain ⟨hgood, ⟨hδs, hδm, hsc⟩, ⟨hmt, hjt, hθm, hexp⟩, hlJ⟩ := hT t h0 htT
  obtain ⟨hx0, hx1, -⟩ := hsc d hS.two_le
  have ht1 := htT.trans hT1
  have hδ := del_pos h0 ht1
  have hδ1 := del_le_one h0 ht1
  have hd2 := hS.two_le
  have hd : 1 ≤ d := le_trans (by norm_num) hd2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hG := hS.degree_le
  have hm0 : (0 : ℝ) < mB t := by
    by_contra hcon
    have : (mB t : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hδm
    linarith
  have hm : 1 ≤ mB t := by exact_mod_cast hm0
  have hjl := le_jB t
  have hj0 : (0 : ℝ) < jB t := by linarith
  have hj : 1 ≤ jB t := by exact_mod_cast hj0
  have hj2 : (jB t : ℝ) ≤ 2 * del t * mB t := by
    have := jB_lt h0 ht1
    linarith
  have hb0 : 0 < C / (jB t : ℝ) := div_pos hC hj0
  have hbt : C / (jB t : ℝ) ≤ 2 * C * t * (del t)⁻¹ ^ 1004 := by
    calc C / (jB t : ℝ) ≤ C / (del t * mB t) :=
          div_le_div_of_nonneg_left hC.le (by linarith) hjl
      _ = C * (1 / (del t * mB t)) := by ring
      _ ≤ C * (2 * t * (del t)⁻¹ ^ 1004) := mul_le_mul_of_nonneg_left hjt hC.le
      _ = _ := by ring
  have hP0 : 0 ≤ t * (del t)⁻¹ ^ 1004 := by positivity
  refine ⟨(Ls V (mB t)).card, score G d (jB t) (mB t), fun Y => rhoT G d t (act G lam (rt t) Y),
    fun Y => cT G t (act G lam (rt t) Y), fun Q Y z => ⟨score_nonneg Q Y z, ?_⟩, ?_, ?_, ?_⟩
  · refine (le_trans (av_mono fun l _ => ?_)
      (htouch V G d hd2 hG (fun _ => 1) Q.1 Q.2 z (jB t) (mB t) hj)).trans ?_
    · split_ifs with h6 h7 h7
      · exact le_rfl
      · exact absurd ⟨h6.1, qual_sub (mark_mem h6.2)⟩ h7
      · exact zero_le_one
      · exact le_rfl
    · calc _ ≤ 2 * C * t * (del t)⁻¹ ^ 1004 := hbt
        _ = 2 * C * (t * (del t)⁻¹ ^ 1004) := by ring
        _ ≤ (80 + 2 * C) * (t * (del t)⁻¹ ^ 1004) :=
            mul_le_mul_of_nonneg_right (by linarith) hP0
        _ = _ := by ring
  · intro Q hQ X W E B _ _ hE
    refine (sum_score_red_le (lam := lam) (r := rt t) (X := X) (W := W) (E := E) hd hG hj hQ).trans ?_
    have := uw_one_ge h3 h0 ht1 (sys_act hS _) unifOrd_isOrd hQ hx0 hx1 hE hm (mB_le_hB t)
    have e : 2 * (aa d - 1000 * del t) * al t = 2 * loss d t := by unfold loss; ring
    rw [e]
    linarith
  · intro Q hQ X S E _ hE hU
    set ℓ := act G lam (rt t) (obs X S E) with hℓ
    have hbig := big_mass hδ hm hQ (hgood V G d ℓ hdδ (sys_act hS _) Q hQ hE) hU
    obtain ⟨Te, hTe⟩ := exists_tests (G := G) (ℓ := ℓ) (Q := Q) (X := X) hj2 hδs hδm
    have hPle : av d (mB t) (fun l => if BigP G t ℓ Q X l then (1 : ℝ) else 0) ≤ 1 := by
      refine le_trans (av_mono fun l _ => ?_) (av_SL_le_one (ℓ := ℓ) hd hG (mB t) hQ)
      split_ifs with h6 h7 h7
      · exact le_rfl
      · exact absurd h6.1.1.1 h7
      · exact zero_le_one
      · exact le_rfl
    have hTb : ∀ z, av d (mB t) (fun l => if BigP G t ℓ Q X l ∧ z ∈ Te l then (1 : ℝ) else 0) ≤
        C / jB t := fun z => by
      refine le_trans (av_mono fun l hl => ?_)
        (htouch V G d hd2 hG ℓ Q.1 Q.2 z (jB t) (mB t) hj)
      split_ifs with h6 h7 h7
      · exact le_rfl
      · refine absurd ⟨h6.1.1.1, ?_⟩ h7
        exact (Finset.mem_union.1 ((hTe l hl h6.1).1 h6.2)).imp_right fun h =>
          (Finset.mem_filter.1 h).1
      · exact zero_le_one
      · exact le_rfl
    set θ := t ^ (3 / 2 : ℝ) with hθ
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos h0 _
    have hθ1 : θ ≤ 1 := Real.rpow_le_one h0.le ht1 (by norm_num)
    have hN1 : (2 - 11 * del t) * mB t ≤ numT t := Nat.le_ceil _
    have hN2 : (numT t : ℝ) ≤ 2 * mB t := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (2 - 11 * del t) * mB t from
        mul_nonneg (by linarith) hm0.le)
      unfold numT
      linarith
    have hθN : θ * numT t ≤ 1 := by
      calc θ * numT t ≤ θ * (2 * mB t) := mul_le_mul_of_nonneg_left hN2 hθ0.le
        _ = 2 * θ * mB t := by ring
        _ ≤ 1 := hθm.trans hδ1
    have hs : 0 < del t * θ * mB t := by positivity
    have hmean := hit_mean_ge (d := d) hθ0.le hθ1 hθN (A := Sᶜ) (P := BigP G t ℓ Q X) (Te := Te)
      fun l hl hb => ⟨tests_subset hj hl hb (hTe l hl hb).1, (hTe l hl hb).2⟩
    have htail := hit_tail (d := d) (m := mB t) (N := numT t) hc0
      (fun A u b s a f => hdev V A u b s a f) hθ0.le hθ1 hs hb0 Sᶜ
      (P := BigP G t ℓ Q X) (Te := Te) (fun l hl hb => (hTe l hl hb).2) hPle hTb
    set W := hit d (mB t) (BigP G t ℓ Q X) Te with hW
    have hd1 : 1 / (d : ℝ) ≤ del t := by
      have h6 : 1 / (d : ℝ) ≤ del t ^ 2 := by
        rw [div_le_iff₀ hd']
        have := mul_lt_mul_of_pos_left hdδ (pow_pos hδ 2)
        rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow] at this
        exact this.le
      exact h6.trans (by rw [sq]; exact mul_le_of_le_one_left hδ.le hδ1)
    have hthr := mean_arith (a := aa d) (D := d) (t := t) hδ hδs hθ0.le hm0.le
      (by rw [aa]; field_simp) hd1 (by positivity) h0.le hN1 hN2 hθm
    have hthr2 : 2 * (aa d - 500 * del t) * (1 - t) * θ * mB t + del t * θ * mB t ≤ avg θ Sᶜ W := by
      refine hthr.trans (le_trans (mul_le_mul_of_nonneg_left hbig ?_) hmean)
      have h6 : 0 ≤ θ * numT t := mul_nonneg hθ0.le (Nat.cast_nonneg _)
      nlinarith
    calc _ ≤ avg θ Sᶜ (fun B => if del t * θ * mB t ≤ |W B - avg θ Sᶜ W| then 1 else 0) := by
          refine avg_mono hθ0.le hθ1 fun B _ => ?_
          by_cases h6 : ∑ z ∈ B, score G d (jB t) (mB t) Q (obs X (S ∪ B) E) z <
              2 * (aa d - 500 * del t) * (1 - t) * θ * mB t
          · have h7 := hit_le_score (d := d) (Te := Te) hj (fun l hl hb => (hTe l hl hb).1) B
            have h8 : del t * θ * mB t ≤ |W B - avg θ Sᶜ W| := by
              rw [abs_sub_comm]
              refine le_trans ?_ (le_abs_self _)
              have : W B ≤ ∑ z ∈ B, score G d (jB t) (mB t) Q (obs X (S ∪ B) E) z := h7
              linarith
            rw [ite_eq_left h6, ite_eq_left h8]
          · rw [ite_eq_right h6]; split_ifs <;> norm_num
      _ ≤ _ := htail
      _ ≤ 2 * Real.exp (-(c / (3 * C) * (del t ^ 3 * θ * (mB t : ℝ) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
          exact exponent_arith hc0 hC hδ hδ1 hθ0 hm0 hjl (Nat.cast_nonneg _) hN2
      _ ≤ √t / 2 := hexp
  · intro X S E _
    exact testFamily_mono (testFamily hd2 hG hj hm hmt hlJ) (by linarith) hδ

end CriticalMixing.HardCoreUpper.High
