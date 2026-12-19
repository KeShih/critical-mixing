import CriticalMixing.HardCore.Upper.Rounds.Coins
import CriticalMixing.HardCore.Upper.Influence.Scales

/-!
# From scores to the failure event

The failure event is (7.14): the blue score is below `2 (a - 500 δ) (1 - t) θ m`. Given the merged
record the blue score is a linear function of independent coins of density `β`, so `coinDeviation`
applies. If the total score is at most `2 (a - 750 δ) ϖ m`, with `ϖ = t + (1 - t) θ`, the blue score is
too large for its mean. Otherwise the bound on the red score makes it too large again.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A linear score exceeds its mean by `s` with small probability. -/
theorem score_tail {c : ℝ} (hc : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V)
      (u b s : ℝ) (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b →
      (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      ∑ B ∈ A.powerset, bern u A B *
        (if s ≤ |f B - ∑ B' ∈ A.powerset, bern u A B' * f B'| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s)))) (hc0 : 0 < c)
    (W : Finset V) (f : V → ℝ) {b u s v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 0 < s) (hb : 0 < b)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ b) (hv : u * ∑ z ∈ W, f z ≤ v) :
    avg u W (fun B => if s ≤ ∑ z ∈ B, f z - u * ∑ z ∈ W, f z then 1 else 0) ≤
      2 * Real.exp (-(c * s ^ 2 / (b * (v + s)))) := by
  have h := hc V W u b s f (fun B => ∑ z ∈ B, f z) hu0 hu1 hs hb (fun z _ => hf z) ?_
  swap
  · intro z _ B _
    have e : ∑ w ∈ insert z B, f w - ∑ w ∈ B.erase z, f w = f z := by
      have e0 : insert z B = insert z (B.erase z) := by
        ext w; by_cases hw : w = z <;> simp [hw]
      rw [e0, Finset.sum_insert (Finset.notMem_erase z B)]
      ring
    rw [e, abs_of_nonneg (hf z).1]
  have hmean : ∑ B' ∈ W.powerset, bern u W B' * ∑ z ∈ B', f z = u * ∑ z ∈ W, f z :=
    avg_linear u W f
  rw [hmean] at h
  have hsq : u * ∑ z ∈ W, f z ^ 2 ≤ b * v := by
    have : ∑ z ∈ W, f z ^ 2 ≤ b * ∑ z ∈ W, f z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hf z).2 (hf z).1
    calc u * ∑ z ∈ W, f z ^ 2 ≤ u * (b * ∑ z ∈ W, f z) := mul_le_mul_of_nonneg_left this hu0
      _ = b * (u * ∑ z ∈ W, f z) := by ring
      _ ≤ b * v := mul_le_mul_of_nonneg_left hv hb.le
  have hsum0 : 0 ≤ u * ∑ z ∈ W, f z ^ 2 :=
    mul_nonneg hu0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (avg_mono hu0 hu1 fun B _ => ?_) (h.trans ?_)
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (le_abs_self _)) h2
    · exact zero_le_one
    · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc u * ∑ z ∈ W, f z ^ 2 + b * s ≤ b * v + b * s := by linarith
      _ = _ := by ring

/-- The scales needed for the deviation bounds. -/
theorem test_scales (A : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T →
      1000 * del t ≤ 1 / 2 ∧ t ≤ 1 / 4 ∧ 0 < al t ∧
        t ^ (-1 / 4 : ℝ) + 1 ≤ c * del t ^ 2 * (t ^ (3 / 2 : ℝ) * mB t) / (C * t * (del t)⁻¹ ^ A) := by
  obtain ⟨T₁, h1, h1', h1''⟩ := small_and (del_le_of_small (show (0 : ℝ) < 1 / 2000 by norm_num))
    al_ge
  obtain ⟨T₂, h2, h2', h2''⟩ := rpow_mul_del_inv_pow_le (A + 1002)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < c / (4 * C) by positivity)
  refine ⟨min (min T₁ T₂) (1 / 4), by positivity, (min_le_left _ _).trans ((min_le_left _ _).trans h1'),
    fun t h0 hT => ?_⟩
  have hT1 : t ≤ T₁ := hT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : t ≤ T₂ := hT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := hT1.trans h1'
  obtain ⟨k1, k2⟩ := h1'' t h0 hT1
  have k3 := h2'' t h0 hT2
  have hd := del_pos h0 ht1
  have hal : 0 < al t := lt_of_lt_of_le (by positivity) k2
  refine ⟨by linarith, hT.trans (min_le_right _ _), hal, ?_⟩
  have hq : (0 : ℝ) < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  have hqi : t ^ (-1 / 4 : ℝ) = (t ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg h0.le]; norm_num
  have hq1 : 1 ≤ t ^ (-1 / 4 : ℝ) := by
    rw [hqi]; exact (one_le_inv₀ hq).2 (Real.rpow_le_one h0.le ht1 (by norm_num))
  have h32 : t ^ (3 / 2 : ℝ) = t * t * t ^ (-1 / 4 : ℝ) * t ^ (-1 / 4 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one t]
    nth_rewrite 3 [← Real.rpow_one t]
    rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
  have e : c * del t ^ 2 * (t ^ (3 / 2 : ℝ) * mB t) / (C * t * (del t)⁻¹ ^ A) =
      t ^ (-1 / 4 : ℝ) * (c / C * (t ^ (-1 / 4 : ℝ) * (del t ^ (A + 2) * al t))) := by
    rw [h32, al, pow_add, inv_pow]; field_simp
  rw [e]
  have k4 : 2 ≤ c / C * (t ^ (-1 / 4 : ℝ) * (del t ^ (A + 2) * al t)) := by
    have h5 : del t ^ (A + 1002) / 2 ≤ del t ^ (A + 2) * al t := by
      have := mul_le_mul_of_nonneg_left k2 (pow_nonneg hd.le (A + 2))
      refine le_trans (le_of_eq ?_) this
      rw [show A + 1002 = A + 2 + 1000 by ring, pow_add _ (A + 2)]; ring
    have h6 : 4 * C / c * t ^ (1 / 4 : ℝ) ≤ del t ^ (A + 1002) := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at k3
      calc 4 * C / c * t ^ (1 / 4 : ℝ) ≤ 4 * C / c * (c / (4 * C) * del t ^ (A + 1002)) := by
            gcongr
        _ = _ := by field_simp
    have h7 : 2 * C / c * t ^ (1 / 4 : ℝ) ≤ del t ^ (A + 2) * al t := by
      refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h6 zero_le_two).trans h5)
      ring
    calc (2 : ℝ) = c / C * ((t ^ (1 / 4 : ℝ))⁻¹ * (2 * C / c * t ^ (1 / 4 : ℝ))) := by field_simp
      _ ≤ _ := by rw [hqi]; gcongr
  nlinarith

theorem red_gap {a δ : ℝ} (hδ : 0 ≤ δ) (ha : a ≤ 3 / 2) :
    a - 1000 * δ ≤ (a - 750 * δ) * (1 - 100 * δ) := by
  have h1 := mul_nonneg hδ (sub_nonneg.2 ha)
  have h2 := mul_nonneg hδ hδ
  linarith

/-- **The bound (7.4) given the merged record.** The red score is small on the event `P`, and the blue
score is not small. -/
theorem merged_tail {c : ℝ} (hc : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V)
      (u b s : ℝ) (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b →
      (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      ∑ B ∈ A.powerset, bern u A B *
        (if s ≤ |f B - ∑ B' ∈ A.powerset, bern u A B' * f B'| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s)))) (hc0 : 0 < c)
    {t a b : ℝ} (h0 : 0 < t) (h4 : t ≤ 1 / 4) (hδ : 1000 * del t ≤ 1 / 2) (hal : 0 < al t)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2) (hb : 0 < b)
    (hexp : t ^ (-1 / 4 : ℝ) + 1 ≤ c * del t ^ 2 * (t ^ (3 / 2 : ℝ) * mB t) / b)
    (W : Finset V) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ b) (P : Finset V → Prop)
    (hP : ∀ B ⊆ W, P B → ∑ z ∈ W \ B, f z ≤ 2 * (a - 1000 * del t) * al t) :
    avg (betaB t) W (fun B => if P B ∧
      ¬∑ z ∈ B, f z < 2 * (a - 500 * del t) * (1 - t) * t ^ (3 / 2 : ℝ) * mB t then 1 else 0) ≤
      Real.exp (-t ^ (-1 / 4 : ℝ)) := by
  have hd := del_pos h0 (by linarith)
  set δ := del t with hδd
  set θ := t ^ (3 / 2 : ℝ) with hθ
  have hm : 0 < (mB t : ℝ) := by exact_mod_cast mB_pos_of_al hal
  set m : ℝ := (mB t : ℝ) with hmd
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h0 _
  have hθt : θ ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rwa [Real.rpow_one] at this
  set ϖ := t + (1 - t) * θ with hϖ
  have h1t : 0 < (1 - t) * θ := mul_pos (by linarith) hθ0
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ2 : ϖ ≤ 2 * t := by
    have := mul_le_of_le_one_left hθ0.le (by linarith : 1 - t ≤ 1)
    linarith
  have hβ : betaB t = (1 - t) * θ / ϖ := rfl
  have hβ0 : 0 ≤ betaB t := by rw [hβ]; positivity
  have hβ1 : 1 - betaB t = t / ϖ := by rw [hβ]; field_simp; ring
  have hβ1' : 1 / 2 ≤ 1 - betaB t := by rw [hβ1, le_div_iff₀ hϖ0]; linarith
  have hβle : betaB t ≤ 1 := by linarith
  set F := ∑ z ∈ W, f z with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun z _ => (hf z).1
  -- both cases end in the same exponent
  have hfin : ∀ {p q : ℝ}, p ≤ 2 * Real.exp (-q) → c * δ ^ 2 * (θ * m) / b ≤ q →
      p ≤ Real.exp (-t ^ (-1 / 4 : ℝ)) := by
    intro p q h1 h2
    have h3 : Real.exp (-q) ≤ Real.exp (-t ^ (-1 / 4 : ℝ)) * Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-t ^ (-1 / 4 : ℝ))).le
    linarith
  by_cases hcase : F ≤ 2 * (a - 750 * δ) * ϖ * m
  · set M := (1 - t) * θ * m with hM
    have hM0 : 0 < M := by positivity
    have hβF : betaB t * F ≤ 2 * (a - 750 * δ) * M := by
      calc betaB t * F ≤ betaB t * (2 * (a - 750 * δ) * ϖ * m) :=
            mul_le_mul_of_nonneg_left hcase hβ0
        _ = _ := by rw [hβ, hM]; field_simp
    have hs : 0 < 500 * δ * M := by positivity
    have hv : betaB t * F ≤ 3 * M :=
      hβF.trans (mul_le_mul_of_nonneg_right (by linarith) hM0.le)
    refine hfin ((avg_mono hβ0 hβle fun B _ => ?_).trans
      (score_tail hc hc0 W f hβ0 hβle hs hb hf hv)) ?_
    · by_cases h : P B ∧ ¬∑ z ∈ B, f z < 2 * (a - 500 * δ) * (1 - t) * θ * m
      · have h2 := not_lt.1 h.2
        have h3 : 2 * (a - 500 * δ) * (1 - t) * θ * m = 2 * (a - 500 * δ) * M := by
          rw [hM]; ring
        rw [ite_eq_left h, ite_eq_left]
        rw [h3] at h2
        change 500 * δ * M ≤ _ - betaB t * F
        linarith
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    · rw [div_le_div_iff₀ hb (by positivity)]
      have h2 : 3 * M + 500 * δ * M ≤ 4 * M := by
        have := mul_le_mul_of_nonneg_right (by linarith : 500 * δ ≤ 1) hM0.le
        linarith
      have h3 : θ * m ≤ 2 * M := by
        have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - t) (mul_pos hθ0 hm).le
        rw [hM]; linarith
      calc c * δ ^ 2 * (θ * m) * (b * (3 * M + 500 * δ * M)) ≤
            c * δ ^ 2 * (2 * M) * (b * (4 * M)) := by gcongr
        _ = 8 * (c * δ ^ 2 * M ^ 2 * b) := by ring
        _ ≤ 250000 * (c * δ ^ 2 * M ^ 2 * b) := by
            have : 0 < c * δ ^ 2 * M ^ 2 * b := by positivity
            linarith
        _ = _ := by ring
  · push Not at hcase
    have htm : 0 < t * m := mul_pos h0 hm
    have hFbig : θ * m ≤ F := by
      have h2 : 1 * (ϖ * m) ≤ 2 * (a - 750 * δ) * (ϖ * m) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : θ * m ≤ ϖ * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
      linarith
    have hFpos : 0 < F := (mul_pos hθ0 hm).trans_le hFbig
    have hg : 2 * (a - 750 * δ) * (t * m) ≤ (1 - betaB t) * F := by
      rw [hβ1]
      calc 2 * (a - 750 * δ) * (t * m) = t / ϖ * (2 * (a - 750 * δ) * ϖ * m) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hcase.le (by positivity)
    have hs : 0 < 50 * δ * F := by positivity
    have hv : betaB t * F ≤ F := mul_le_of_le_one_left hF0 hβle
    refine hfin ((avg_mono hβ0 hβle fun B hB => ?_).trans
      (score_tail hc hc0 W f hβ0 hβle hs hb hf hv)) ?_
    · by_cases h : P B ∧ ¬∑ z ∈ B, f z < 2 * (a - 500 * δ) * (1 - t) * θ * m
      · have h2 := hP B hB h.1
        have h3 : ∑ z ∈ W \ B, f z + ∑ z ∈ B, f z = F := Finset.sum_sdiff hB
        rw [ite_eq_left h, ite_eq_left]
        change 50 * δ * F ≤ _ - betaB t * F
        have h4 := red_gap hd.le ha2
        have h5 : 2 * (a - 1000 * δ) * al t ≤ (1 - 100 * δ) * ((1 - betaB t) * F) := by
          calc 2 * (a - 1000 * δ) * al t = 2 * (t * m) * (a - 1000 * δ) := by rw [al]; ring
            _ ≤ 2 * (t * m) * ((a - 750 * δ) * (1 - 100 * δ)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (1 - 100 * δ) * (2 * (a - 750 * δ) * (t * m)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hg (by linarith)
        have h6 : 1 / 2 * (100 * δ * F) ≤ (1 - betaB t) * (100 * δ * F) :=
          mul_le_mul_of_nonneg_right hβ1' (by positivity)
        linarith
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    · rw [div_le_div_iff₀ hb (by positivity)]
      have h2 : F + 50 * δ * F ≤ 2 * F := by
        have := mul_le_mul_of_nonneg_right (by linarith : 50 * δ ≤ 1) hF0
        linarith
      calc c * δ ^ 2 * (θ * m) * (b * (F + 50 * δ * F)) ≤
            c * δ ^ 2 * F * (b * (2 * F)) := by gcongr
        _ = 2 * (c * δ ^ 2 * F ^ 2 * b) := by ring
        _ ≤ 2500 * (c * δ ^ 2 * F ^ 2 * b) := by
            have : 0 < c * δ ^ 2 * F ^ 2 * b := by positivity
            linarith
        _ = _ := by ring

/-- The passage from scores to tests, in one degree range. -/
theorem blockTestsOn_of_scores (hcoin : CoinDeviation) {P : ℕ → ℝ → Prop} (hs : BlockScoresOn P) :
    BlockTestsOn P := by
  obtain ⟨c, hc0, hc⟩ := hcoin
  obtain ⟨C, T₁, A, hC, hT₁, hs⟩ := hs
  obtain ⟨T₂, hT₂, hT₂1, hsc⟩ := test_scales A hC hc0
  refine ⟨C, min T₁ T₂, A, hC, lt_min hT₁ hT₂, ?_⟩
  intro V _ _ G d lam Ω t h0 hT hS hΩ hPd
  obtain ⟨hδ, h4, hal, hexp⟩ := hsc t h0 (hT.trans (min_le_right _ _))
  obtain ⟨M, f, ρ, w, hf, hred, hblue, htest⟩ :=
    hs V G d lam Ω t h0 (hT.trans (min_le_left _ _)) hS hΩ hPd
  have hd := del_pos h0 (by linarith : t ≤ 1)
  refine ⟨M, fun Q Y' B => ∑ z ∈ B, f Q Y' z <
    2 * (aa d - 500 * del t) * (1 - t) * t ^ (3 / 2 : ℝ) * mB t, ρ, w, ?_, ?_, htest⟩
  · intro Q hQ X W E hX
    refine le_trans (le_of_eq ?_) (merged_tail hc hc0 h0 h4 hδ hal (one_le_aa hS.two_le)
      (aa_le hS.two_le) (by positivity) hexp W (f Q (obs X W E)) (hf Q (obs X W E))
      (fun B => EQ G d Ω t (act G lam (rt t) (obs X (W \ B) E)) Q)
      fun B hB hE => hred Q hQ X W E B hX hB hE)
    unfold avg
    exact Finset.sum_congr rfl fun B _ => by congr 1
  · intro Q hQ X S E hX hE hU
    refine le_trans (le_of_eq ?_) (hblue Q hQ X S E hX hE hU)
    exact Finset.sum_congr rfl fun B _ => by congr 1

theorem testFamily_mono {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ} {t : ℝ} {ℓ : V → ℝ}
    {C C' : ℝ} {A A' M : ℕ} {ρ : St V → Fin M → ℝ} {c : St V → Fin M → V → ℝ}
    (h : TestFamily G d Ω t ℓ C A ρ c) (hC : 0 ≤ C) (hCC : C ≤ C') (hA : A ≤ A') (h0 : 0 < t)
    (h1 : t ≤ 1) : TestFamily G d Ω t ℓ C' A' ρ c :=
  { h with
    c_sum := fun Q k => (h.c_sum Q k).trans
      (mul_le_mul_of_nonneg_right hCC (Nat.cast_nonneg d))
    column := fun z => by
      refine (h.column z).trans ?_
      have h2 := one_le_del_inv h0 h1
      have h3 : 0 ≤ (del t)⁻¹ ^ A := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCC (Nat.cast_nonneg d))
        (pow_le_pow_right₀ h2 hA) h3
        (mul_nonneg (hC.trans hCC) (Nat.cast_nonneg d)) }

/-- Two complementary degree ranges. -/
theorem blockTests_of_cases {P : ℕ → ℝ → Prop} (h1 : BlockTestsOn P)
    (h2 : BlockTestsOn fun d t => ¬P d t) : BlockTests := by
  obtain ⟨C₁, T₁, A₁, hC₁, hT₁, h1⟩ := h1
  obtain ⟨C₂, T₂, A₂, hC₂, hT₂, h2⟩ := h2
  refine ⟨max C₁ C₂, min (min T₁ T₂) 1, max A₁ A₂, lt_max_of_lt_left hC₁, by positivity, ?_⟩
  intro V _ _ G d lam Ω t h0 hT hS hΩ _
  have hT1 : t ≤ T₁ := hT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : t ≤ T₂ := hT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := hT.trans (min_le_right _ _)
  by_cases hP : P d t
  · obtain ⟨M, Vf, ρ, c, k1, k2, k3⟩ := h1 V G d lam Ω t h0 hT1 hS hΩ hP
    exact ⟨M, Vf, ρ, c, k1, k2, fun X S E hX =>
      testFamily_mono (k3 X S E hX) hC₁.le (le_max_left _ _) (le_max_left _ _) h0 ht1⟩
  · obtain ⟨M, Vf, ρ, c, k1, k2, k3⟩ := h2 V G d lam Ω t h0 hT2 hS hΩ hP
    exact ⟨M, Vf, ρ, c, k1, k2, fun X S E hX =>
      testFamily_mono (k3 X S E hX) hC₂.le (le_max_right _ _) (le_max_right _ _) h0 ht1⟩

/-- **Proposition 7.1 from the scores of Sections 8 and 9.** -/
theorem blockTests (hm : ModerateScores) (hh : HighScores) (hcoin : CoinDeviation) : BlockTests := by
  refine blockTests_of_cases (P := fun d t => (d : ℝ) ≤ (del t)⁻¹ ^ 2)
    (blockTestsOn_of_scores hcoin hm) ?_
  have h := blockTestsOn_of_scores hcoin hh
  simpa only [not_le] using h

end CriticalMixing.HardCoreUpper.Rounds
