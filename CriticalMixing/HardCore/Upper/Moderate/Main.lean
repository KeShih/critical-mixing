import CriticalMixing.HardCore.Upper.Moderate.Blue
import CriticalMixing.HardCore.Upper.Moderate.Small

/-!
# The scores at moderate degree

`moderateScores` is the case `d ≤ δ ^ (-2)` of `BlockScoresOn`, Sections 8.3 to 8.5 of the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

open Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t : ℝ} {lam : V → ℝ}

/-- On `E_Q` most walks are regular at all tested positions, (8.6). -/
theorem Moderate.good_of_EQ (hW : WalkContraction) (hS : Sys G d lam 1) (hsz : Sz G d t) {c c₀ : ℝ}
    (hsm : Small c₀ (c / 2) t) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hF : ∀ ℓ, Sys G d ℓ 1 → ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q)
    {Q : St V} (hQ : Nontop G Q) {Y : Rec V}
    (hE : EQ G d (detOrd ρ₀) t (act G lam (rt t) Y) Q) :
    1 - del t ≤ pavg G ρ₀ d (mB t) Q fun p =>
      if Tst G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) Y) 0 Q p then 1 else 0 := by
  obtain ⟨-, h, hh, hZ⟩ := hE
  have hδ := hsz.del_pos
  have hδ1 : del t ≤ 1 := by linarith [hsz.del_le]
  have hr : 0 ≤ rt t := (rt_pos hsm.t_pos hsm.t_le).le
  have hd0 : (0 : ℝ) < d := by have := hsz.two_le; positivity
  rw [act_eq] at hZ
  obtain ⟨hS', hfree, hle⟩ := sys_fld (G := G) hS.two_le hS.degree_le hS.nonneg hS.le hr
    (Fr G lam (rt t) Y) hh
  set ℓ := fld (freeAct lam (rt t) (Fr G lam (rt t) Y)) h with hℓ
  set κ₁ := c / 2 * del t ^ 160 with hκ₁
  have h160 : del t ^ 160 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have h220 : del t ^ 220 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hκ0 : 0 < κ₁ := by positivity
  have hκ1 : κ₁ ≤ 1 := by
    calc κ₁ ≤ 1 * 1 := by rw [hκ₁]; gcongr; linarith
      _ = 1 := one_mul 1
  have hκd : κ₁ ≤ 1 / d := by
    have h1 : del t ^ 2 * d ≤ 1 := by
      calc del t ^ 2 * (d : ℝ) ≤ del t ^ 2 * (del t)⁻¹ ^ 2 := by gcongr; exact hsz.d_le
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
    rw [le_div_iff₀ hd0]
    calc κ₁ * d ≤ 1 * del t ^ 2 * d := by
          rw [hκ₁]
          have : del t ^ 160 ≤ del t ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
          gcongr
          linarith
      _ ≤ 1 := by linarith
  have hL : ∀ Q' : St V, Nontop G Q' → ¬Reg G d t lam (del t ^ 220) (Fr G lam (rt t) Y) Q' →
      ∀ k, KB t + 2 ≤ k → κ₁ * del t ^ 220 ≤ loss G ρ₀ ℓ k Q' := by
    intro Q' hQ' hreg k hk
    refine le_trans ?_ (local_loss (ρ₀ := ρ₀) (lam := lam) hW hS' (hF ℓ hS') hc0.le hfree hle hκ0.le
      hκ1 le_rfl hκd hQ' hk)
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    unfold Reg at hreg
    linarith
  have h1 := many_regular (ρ₀ := ρ₀) hW hS' (by positivity : 0 < κ₁ * del t ^ 220)
    ((mul_le_of_le_one_left (by positivity) hκ1).trans h220) hL (mB t) 0 Q hQ
  refine le_trans ?_ h1
  have h2 : loss G ρ₀ ℓ (mB t + KB t + 3) Q ≤ 3 * al t := by
    have h3 : 1 - (aa d - 1000 * del t) * al t < Z G (detOrd ρ₀) ℓ (mB t + KB t + 3) Q := hZ
    have h4 := ((hW V G d ℓ (detOrd ρ₀) hS' (isOrd_detOrd ρ₀) Q hQ).2 (mB t + KB t + 3)).2.2
    have h5 : 0 ≤ Z G (detOrd ρ₀) ℓ (mB t + KB t + 3) Q := Z_nonneg (isOrd_detOrd ρ₀) _ Q
    have h6 := al_nonneg hsm.t_pos
    have h7 := aa_le hsz.two_le
    have h8 : (aa d - 1000 * del t) * al t ≤ 3 / 2 * al t := by gcongr; linarith
    unfold loss
    nlinarith
  have h3 : loss G ρ₀ ℓ (mB t + KB t + 3) Q / (κ₁ * del t ^ 220) ≤ del t :=
    (div_le_div_of_nonneg_right h2 (by positivity)).trans hsm.good
  linarith

/-- **The scores of Section 8.** Besides the four hypotheses of the plan it uses `WeitzRecursion`, which
relates `SquaredContraction` to the marginals of the queries. -/
theorem moderateScores (h1 : CandidateLemma) (h2 : WalkContraction) (h3 : SquaredContraction)
    (h4 : CoinDeviation) (h5 : WeitzRecursion) : ModerateScores := by
  obtain ⟨T₁, hT₁, hcand⟩ := h1
  obtain ⟨c₀, hc₀, hcoin⟩ := h4
  obtain ⟨c, hc, hc1, hstep⟩ := exists_stepFacts h5 h3
  obtain ⟨T₂, hT₂, hT₂', hsmall⟩ := exists_small_sizes hc₀ (half_pos hc)
  refine ⟨126, min T₁ T₂, 1004, by norm_num, lt_min hT₁ hT₂, ?_⟩
  intro V _ _ G d lam Ω t h0 hT hS hΩ hP
  have hsm := hsmall t h0 (hT.trans (min_le_right _ _))
  have hd := hS.two_le
  have hd0 : (0 : ℝ) < d := by positivity
  have hP' : (d : ℝ) ≤ (del t)⁻¹ ^ 2 := hP
  have hδ := del_pos h0 hsm.t_le
  have hδ1 := del_le_one h0 hsm.t_le
  have hx1 := one_le_del_inv h0 hsm.t_le
  obtain ⟨ρ₀, rfl⟩ : ∃ ρ₀, Ω = detOrd ρ₀ := by
    rcases hΩ with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hP' (not_le.2 h)
  have hsz : Sz G d t := ⟨hd, hS.degree_le, hδ, hsm.del_le.trans (by norm_num), hP'⟩
  have hC : CandAt G d t lam ρ₀ := fun F Q hQ hreg =>
    hcand V G d lam ρ₀ F Q t h0 (hT.trans (min_le_left _ _)) hS hP' hQ hreg
  have hr : 0 ≤ rt t := (rt_pos h0 hsm.t_le).le
  refine ⟨1, score G ρ₀ d t lam, fun _ _ _ => 1, fun Y Q _ z => coef G ρ₀ d t lam Y Q z, ?_, ?_, ?_, ?_⟩
  · intro Q Y z
    exact ⟨score_nonneg hδ.le hδ1 Q Y z,
      (score_le hd hS.degree_le hδ.le hδ1 hsm.j_pos Q Y z).trans (hsm.score d hP')⟩
  · intro Q hQ X W E B _ _ hE
    exact red_bound h2 hS hsz hr hC hQ X hE
  · intro Q hQ X S E _ hE hU
    have hgood := good_of_EQ (ρ₀ := ρ₀) h2 hS hsz hsm hc hc1 (fun ℓ hℓ => hstep V G d ℓ hℓ) hQ hE
    have hdef : Def G ρ₀ d t lam X S E Q := by
      simp only [UQ, Finset.univ_unique, Finset.sum_singleton, one_mul] at hU
      have := (le_max_left _ _).trans hU
      unfold Def
      linarith
    have hθ0 : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h0 _
    have hθ1 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le hsm.t_le (by norm_num)
    have hT₀ : 2 * (aa d - 500 * del t) * (1 - t) * t ^ (3 / 2 : ℝ) * mB t ≤
        t ^ (3 / 2 : ℝ) * mB t * (2 * aa d - 18 * del t) := by
      have ha := one_le_aa hd
      have h6 := hsm.del_le
      have h7 : 0 ≤ 2 * (aa d - 500 * del t) := by linarith
      have h8 : 2 * (aa d - 500 * del t) * (1 - t) ≤ 2 * aa d - 18 * del t := by nlinarith
      have h9 : 0 ≤ t ^ (3 / 2 : ℝ) * (mB t : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h8 h9]
    have key := blue_bound (ρ₀ := ρ₀) (X := X) (S := S) (E := E) hcoin hc₀ hsz hC hQ hsm.m_pos
      hsm.j_pos hθ0 hθ1 hsm.range hgood hdef hT₀
    refine key.trans ?_
    have h6 := hsm.dev d hd hP'
    have h7 := hsm.lose d hd hP'
    unfold eta
    linarith
  · intro X S E _
    have hm := hsm.m_pos
    constructor
    · exact fun _ _ => zero_le_one
    · intro Q; simp
    · exact fun Q _ z => coef_nonneg hd hδ.le hδ1 _ Q z
    · intro Q _ z hz
      have hz' : z ∉ Fr G lam (rt t) (obs X S E) := fun h => (Finset.mem_filter.1 h).2 hz
      simp only [coef]
      split_ifs
      · rw [qual_zero hz', zero_mul]
      · rfl
    · exact fun Q _ z => (coef_le hd hS.degree_le hδ.le hδ1 hsm.j_pos _ Q z).trans (hsm.coef d hP')
    · intro Q _
      refine (coef_sum hsz hm _ Q).trans ?_
      gcongr; norm_num
    · intro z
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      refine (column hsz hm _ z).trans ?_
      calc 4 * (d : ℝ) * (lB t * JB t) ≤ 4 * d * (20 * (del t)⁻¹ ^ 1004) :=
            mul_le_mul_of_nonneg_left hsm.col (by positivity)
        _ ≤ 126 * d * (del t)⁻¹ ^ 1004 := by
            have : 0 ≤ (d : ℝ) * (del t)⁻¹ ^ 1004 := by positivity
            linarith

end CriticalMixing.HardCoreUpper
