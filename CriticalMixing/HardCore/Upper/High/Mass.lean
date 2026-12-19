import CriticalMixing.HardCore.Upper.High.Interior
import CriticalMixing.HardCore.Upper.High.Good

/-!
# Lemma 9.1: the mass of the good paths

On the event `EQ` the walk survives `j` steps with probability at least `1 - 2 x`, `x = (a - 1000 δ) α`. Hence
induced live paths have mass at least `1 - 4 x` at every length `j ≤ m` (`av_IL_ge`), and those that end at a
low label have mass at most `2 x / δ ^ 6` (`av_low_le`). `good_mass` is Lemma 9.1.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ} {ℓ : V → ℝ} {t : ℝ}

/-- The loss `(a - 1000 δ) α` in (6.2). -/
def loss (d : ℕ) (t : ℝ) : ℝ := (aa d - 1000 * del t) * al t

/-- A path of Lemma 9.1: live, induced, and with large total mean on its set `U`. -/
def GoodP (G : SimpleGraph V) (t : ℝ) (ℓ : V → ℝ) (Q : St V) (l : List V) : Prop :=
  IL G ℓ Q.1 Q.2 l ∧ (1 - 6 * del t) * mB t ≤
    ∑ z ∈ (nbr G (jB t) (mB t) Q.2 l).filter (fun z => ℓ z ≠ 0), occ (hc G ℓ) z

/-! ## Survival -/

theorem uw_one_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {Q : St V} (hQ : Nontop G Q) (j : ℕ) :
    (uw G d unifOrd ℓ)^[j] (fun _ => 1) Q ≤ 1 := by
  refine (uw_le_av_SL (g := fun _ => 1) (fun _ => zero_le_one) j Q).trans
    (le_trans (av_mono fun l _ => ?_) (av_SL_le_one (ℓ := ℓ) hd hG j hQ))
  split_ifs
  · rw [mul_one]; exact kap_le_one _
  · exact le_rfl

/-- The derivative mass after `j` steps of a block, on the event `EQ`. -/
theorem block_le (h3 : WalkContraction) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-rt t))) (hΩ : IsOrd Ω) {Q : St V} (hQ : Nontop G Q)
    (hx0 : 0 ≤ loss d t) (hx1 : loss d t ≤ 1) {h : V → ℝ} (hh : ∀ v, |h v| ≤ rt t / 2)
    (hZ : 1 - loss d t < Z G Ω (fld ℓ h) (hB t) Q) {j n : ℕ} (hjn : j + n = hB t) :
    1 - 2 * loss d t ≤ (uw G d Ω ℓ)^[j] (fun Q' => Z G Ω (fld ℓ h) n Q' ^ 2) Q := by
  have hSf := sys_fld (rt_pos h0 h1).le hS hh
  have h5 := (h3 V G d (fld ℓ h) Ω hSf hΩ Q hQ).1 (Z G Ω (fld ℓ h) n) j
  rw [Z, ← Zg_add, hjn, uw_fld] at h5
  refine le_trans ?_ h5
  change 1 - 2 * loss d t ≤ Z G Ω (fld ℓ h) (hB t) Q ^ 2
  nlinarith

theorem Z_sq_le_one (h3 : WalkContraction) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω) {Q : St V}
    (hQ : Nontop G Q) (n : ℕ) : Z G Ω ℓ n Q ^ 2 ≤ 1 :=
  pow_le_one₀ (Z_nonneg hΩ n Q) ((h3 V G d ℓ Ω hS hΩ Q hQ).2 n).2.2

theorem Z_anti (h3 : WalkContraction) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω) {Q : St V}
    (hQ : Nontop G Q) : Antitone fun n => Z G Ω ℓ n Q :=
  antitone_nat_of_succ_le fun n => ((h3 V G d ℓ Ω hS hΩ Q hQ).2 n).2.1

/-- On the event `EQ` the walk survives a block with probability at least `1 - 2 x`. -/
theorem uw_one_ge (h3 : WalkContraction) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-rt t))) (hΩ : IsOrd Ω) {Q : St V} (hQ : Nontop G Q)
    (hx0 : 0 ≤ loss d t) (hx1 : loss d t ≤ 1) (hE : EQ G d Ω t ℓ Q) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ hB t) : 1 - 2 * loss d t ≤ (uw G d Ω ℓ)^[j] (fun _ => 1) Q := by
  obtain ⟨-, h, hh, hZ⟩ := hE
  refine (block_le h3 h0 h1 hS hΩ hQ hx0 hx1 hh hZ (Nat.add_sub_of_le hj')).trans ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact uw_iter_mono_live hΩ (fun Q' _ hQ' =>
    Z_sq_le_one h3 (sys_fld (rt_pos h0 h1).le hS hh) hΩ hQ' _) i Q

/-- Induced live paths of any length `j ≤ m` have mass at least `1 - 4 x`. -/
theorem av_IL_ge (h3 : WalkContraction) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-rt t))) {Q : St V} (hQ : Nontop G Q)
    (hx0 : 0 ≤ loss d t) (hx1 : loss d t ≤ 1) (hE : EQ G d unifOrd t ℓ Q) {j : ℕ} (hj : j ≤ mB t) :
    1 - 4 * loss d t ≤ av d j fun l => if IL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [av_zero, ite_eq_left IL_nil]; linarith
  have hd : 1 ≤ d := le_trans (by norm_num) hS.two_le
  have h5 := (uw_one_ge h3 h0 h1 hS unifOrd_isOrd hQ hx0 hx1 hE hj1 (hj.trans (mB_le_hB t))).trans
    (uw_le_av_SL (g := fun _ => 1) (fun _ => zero_le_one) j Q)
  have h6 := av_SL_le_one (ℓ := ℓ) hd hS.degree_le j hQ
  have h7 : av d j (fun l => if SL G ℓ Q.1 Q.2 l then kap G (Q.2 :: l) * 1 else 0) =
      1 / 2 * (av d j (fun l => if SL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0) +
        av d j fun l => if IL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0) := by
    rw [← av_add, ← av_mul_left]
    refine av_congr fun l _ => ?_
    by_cases hs : SL G ℓ Q.1 Q.2 l <;> by_cases hi : Shared.IsInduced G (Q.2 :: l) <;>
      simp only [hs, hi, IL, kap, and_true, and_false, ite_true, ite_false] <;> norm_num
  rw [h7] at h5
  linarith

/-- Induced live paths of length at most `m` that end at a low label have mass at most `2 x / δ ^ 6`. -/
theorem av_low_le (h3 : WalkContraction) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-rt t))) {Q : St V} (hQ : Nontop G Q)
    (hx0 : 0 ≤ loss d t) (hx1 : loss d t ≤ 1) (hE : EQ G d unifOrd t ℓ Q) {low : V → Prop}
    (hlow : ∀ h : V → ℝ, (∀ v, |h v| ≤ rt t / 2) → ∀ Q' : St V, Nontop G Q' → low Q'.2 →
      Z G unifOrd (fld ℓ h) (KB t) Q' ^ 2 ≤ 1 - del t ^ 6) {j : ℕ} (hj : j < mB t) :
    av d (j + 1) (fun l => if IL G ℓ Q.1 Q.2 l ∧ low (en Q.2 l) then (1 : ℝ) else 0) ≤
      2 * loss d t / del t ^ 6 := by
  have hd : 1 ≤ d := le_trans (by norm_num) hS.two_le
  have hδ := del_pos h0 h1
  obtain ⟨-, h, hh, hZ⟩ := hE
  have hSf := sys_fld (rt_pos h0 h1).le hS hh
  have hjh : j + 1 + (hB t - (j + 1)) = hB t := Nat.add_sub_of_le (by unfold hB; omega)
  have hK : KB t ≤ hB t - (j + 1) := by unfold hB; omega
  set g : V → ℝ := fun v => if low v then 1 else 0 with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [hg]; split_ifs <;> norm_num
  have h5 : 1 - 2 * loss d t ≤
      (uw G d unifOrd ℓ)^[j + 1] (fun Q' => 1 + -del t ^ 6 * g Q'.2) Q := by
    refine (block_le h3 h0 h1 hS unifOrd_isOrd hQ hx0 hx1 hh hZ hjh).trans
      (uw_iter_mono_live unifOrd_isOrd (fun Q' _ hQ' => ?_) j Q)
    have h6 : Z G unifOrd (fld ℓ h) (hB t - (j + 1)) Q' ^ 2 ≤
        Z G unifOrd (fld ℓ h) (KB t) Q' ^ 2 :=
      pow_le_pow_left₀ (Z_nonneg unifOrd_isOrd _ _) (Z_anti h3 hSf unifOrd_isOrd hQ' hK) 2
    by_cases hl : low Q'.2
    · simp only [hg, ite_eq_left hl, mul_one]
      linarith [hlow h hh Q' hQ' hl]
    · simp only [hg, ite_eq_right hl, mul_zero, add_zero]
      exact Z_sq_le_one h3 hSf unifOrd_isOrd hQ' _
  rw [uw_iter_add, uw_iter_mul_left] at h5
  have h6 := uw_one_le (ℓ := ℓ) hd hS.degree_le hQ (j + 1)
  have h7 : av d (j + 1) (fun l => if IL G ℓ Q.1 Q.2 l ∧ low (en Q.2 l) then (1 : ℝ) else 0) =
      av d (j + 1) fun l => if IL G ℓ Q.1 Q.2 l then g (en Q.2 l) else 0 :=
    av_congr fun l _ => by simp only [hg, ite_and]
  rw [h7, le_div_iff₀ (by positivity)]
  have h8 := mul_le_mul_of_nonneg_right
    (av_IL_le_uw (G := G) (d := d) (ℓ := ℓ) unifOrd_isOrd hg0 (j + 1) Q) (pow_pos hδ 6).le
  simp only at h5 h6
  linarith

/-! ## Lemma 9.1 -/

/-- The scale estimates of this section, for `d > δ ^ (-2)`. -/
theorem mass_scales : ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ T →
    del t ≤ 1 / 2000 ∧ 1 ≤ del t * mB t ∧ ∀ d : ℕ, 2 ≤ d → 0 ≤ loss d t ∧ loss d t ≤ 1 ∧
      4 * loss d t + (4 * loss d t + 2 * loss d t / del t ^ 6) / del t ≤ del t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and
    (del_le_of_small (show (0 : ℝ) < 1 / 2000 by norm_num)) (le_mB 1 one_pos)
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨h4, h5⟩ := h3 t h0 hT
  have ht1 := hT.trans h2
  have hδ := del_pos h0 ht1
  refine ⟨h4, ?_, fun d hd => ?_⟩
  · have := mul_le_mul_of_nonneg_left h5 hδ.le
    rwa [one_mul, pow_one, mul_inv_cancel₀ hδ.ne'] at this
  have ha1 := one_le_aa hd
  have ha2 := aa_le hd
  have hα0 := al_nonneg (t := t) h0
  have hα1 := al_le h0 ht1
  have hx0 : 0 ≤ loss d t := mul_nonneg (by linarith) hα0
  have hx : loss d t ≤ 2 * del t ^ 1000 := by
    unfold loss
    calc _ ≤ 2 * al t := mul_le_mul_of_nonneg_right (by linarith) hα0
      _ ≤ _ := by linarith
  have hp : ∀ n : ℕ, 2 ≤ n → del t ^ n ≤ del t * (1 / 2000) := fun n hn => by
    calc del t ^ n ≤ del t ^ 2 := del_pow_le_del_pow h0 ht1 hn
      _ = del t * del t := sq _
      _ ≤ _ := by gcongr
  refine ⟨hx0, ?_, ?_⟩
  · have := hp 1000 (by norm_num)
    nlinarith
  · have e1 : 2 * loss d t / del t ^ 6 ≤ 4 * del t ^ 994 := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
      norm_num
      linarith
    have e2 : 4 * loss d t ≤ 8 * del t ^ 994 := by
      have := del_pow_le_del_pow h0 ht1 (show 994 ≤ 1000 by norm_num)
      linarith
    have e3 : (4 * loss d t + 2 * loss d t / del t ^ 6) / del t ≤ 12 * del t ^ 993 := by
      rw [div_le_iff₀ hδ, mul_assoc, ← pow_succ]
      norm_num
      linarith
    have e4 := hp 994 (by norm_num)
    have e5 := hp 993 (by norm_num)
    linarith

/-- The arithmetic behind (9.2). -/
theorem sum_mean_arith {δ D M J S N : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2000) (hD : 0 < D)
    (hdδ : 1 ≤ δ ^ 2 * D) (hM : 0 ≤ M) (hJ : J ≤ 2 * δ * M) (hS : S ≤ δ * D * M)
    (hN : (M - J) * (D - 1) - S ≤ N) : (1 - 6 * δ) * M ≤ N * ((1 - δ) / D) := by
  have hD1 : D * (1 - δ ^ 2) ≤ D - 1 := by linarith
  have hδ2 : δ ^ 2 ≤ δ * (1 / 2000) := by rw [sq]; gcongr
  have h0 : 0 ≤ D * (1 - δ ^ 2) := mul_nonneg hD.le (by linarith)
  have h1 : (1 - 2 * δ) * M ≤ M - J := by linarith
  have h1' : 0 ≤ (1 - 2 * δ) * M := mul_nonneg (by linarith) hM
  have h2 : (1 - 2 * δ) * M * (D * (1 - δ ^ 2)) ≤ (M - J) * (D - 1) :=
    mul_le_mul h1 hD1 h0 (h1'.trans h1)
  have h3 : (1 - 4 * δ) * M * D ≤ N := by
    have h4 : (1 - 3 * δ) ≤ (1 - 2 * δ) * (1 - δ ^ 2) := by nlinarith [pow_pos hδ 3]
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hM hD.le)
    nlinarith
  have h6 : (1 - 6 * δ) * M ≤ (1 - 4 * δ) * M * (1 - δ) := by
    have : (1 - 6 * δ) ≤ (1 - 4 * δ) * (1 - δ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hM]
  calc (1 - 6 * δ) * M ≤ (1 - 4 * δ) * M * (1 - δ) := h6
    _ = (1 - 4 * δ) * M * D * ((1 - δ) / D) := by field_simp
    _ ≤ N * ((1 - δ) / D) := mul_le_mul_of_nonneg_right h3 (div_nonneg (by linarith) hD.le)

/-- **Lemma 9.1.** -/
theorem good_mass (h1 : TreeComparison) (h2 : WeitzRecursion) (h3 : WalkContraction)
    (h4 : SquaredContraction) : ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (t : ℝ), 0 < t → t ≤ T → (del t)⁻¹ ^ 2 < (d : ℝ) →
      Sys G d ℓ (Real.exp (-rt t)) → ∀ Q : St V, Nontop G Q → EQ G d unifOrd t ℓ Q →
        1 - del t ≤ av d (mB t) fun l => if GoodP G t ℓ Q l then (1 : ℝ) else 0 := by
  obtain ⟨T, hT0, hT1, hT⟩ := small_and
    (P := fun t => ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
      (ℓ h : V → ℝ) (Ω : V → Ord V → ℝ), (del t)⁻¹ ^ 2 < (d : ℝ) →
      Sys G d ℓ (Real.exp (-rt t)) → IsOrd Ω → (∀ v, |h v| ≤ rt t / 2) → ∀ Q : St V, Nontop G Q →
        1 - del t ^ 6 < Z G Ω (fld ℓ h) (KB t) Q ^ 2 → (1 - del t) / d ≤ occ (hc G ℓ) Q.2)
    (by
      obtain ⟨T, hT0, hT1, hT⟩ := interior h1 h2 h4
      exact ⟨T, hT0, hT1, fun t h0 htT V _ _ G d ℓ h Ω => hT V G d ℓ h Ω t h0 htT⟩)
    mass_scales
  refine ⟨T, hT0, hT1, ?_⟩
  intro V _ _ G d ℓ t h0 htT hdδ hS Q hQ hE
  obtain ⟨hint, hδs, hδm, hsc⟩ := hT t h0 htT
  obtain ⟨hx0, hx1, hx2⟩ := hsc d hS.two_le
  have ht1 := htT.trans hT1
  have hδ := del_pos h0 ht1
  have hd : 1 ≤ d := le_trans (by norm_num) hS.two_le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hS1 := sys_one (rt_pos h0 ht1).le hS
  have hm0 : (0 : ℝ) < mB t := by
    by_contra hcon
    have : (mB t : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hδm
    linarith
  have hm : 1 ≤ mB t := by exact_mod_cast hm0
  set low : V → Prop := fun z => occ (hc G ℓ) z < (1 - del t) / d with hlowdef
  have hlow : ∀ h : V → ℝ, (∀ v, |h v| ≤ rt t / 2) → ∀ Q' : St V, Nontop G Q' → low Q'.2 →
      Z G unifOrd (fld ℓ h) (KB t) Q' ^ 2 ≤ 1 - del t ^ 6 := fun h hh Q' hQ' hl => by
    by_contra hcon
    exact absurd (hint V G d ℓ h unifOrd hdδ hS unifOrd_isOrd hh Q' hQ' (not_le.1 hcon))
      (not_le.2 hl)
  have hmain := av_good_ge (ℓ := ℓ) hd hS.degree_le hQ low (m := mB t) (j₀ := jB t) hm hδ
    (fun j hj => av_IL_ge h3 h0 ht1 hS hQ hx0 hx1 hE hj)
    (fun j hj => av_low_le h3 h0 ht1 hS hQ hx0 hx1 hE hlow hj)
  refine le_trans (by linarith) (hmain.trans (av_mono fun l hl => ?_))
  split_ifs with ha hb hb
  · exact le_rfl
  · refine absurd ⟨ha.1, ?_⟩ hb
    have hcard := card_nbr_ge low (j₀ := jB t) ha.1 hl
    have hj0 : (jB t : ℝ) ≤ 2 * del t * mB t := by
      have := jB_lt h0 ht1
      linarith
    have hjm : jB t ≤ mB t := by
      have : (jB t : ℝ) ≤ mB t := by nlinarith
      exact_mod_cast this
    have hsum : ∑ j ∈ Ico (jB t) (mB t), ((ex G ℓ Q.1 Q.2 low (l.take j) : ℝ) - 1) =
        ((mB t : ℝ) - jB t) * (d - 1) -
          ∑ j ∈ Ico (jB t) (mB t), ((d : ℝ) - ex G ℓ Q.1 Q.2 low (l.take j)) := by
      rw [← Nat.cast_sub hjm, ← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at hcard
    have hdδ' : 1 ≤ del t ^ 2 * d := by
      have := mul_lt_mul_of_pos_left hdδ (pow_pos hδ 2)
      rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow] at this
      exact this.le
    refine (sum_mean_arith hδ hδs hd' hdδ' hm0.le hj0 ha.2 hcard).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun z hz => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun z _ hz => hz.1)
      fun z _ _ => occ_nonneg' (hc_isLaw G hS1.nonneg) z)
    exact not_lt.1 (Finset.mem_filter.1 hz).2.2
  · exact zero_le_one
  · exact le_rfl

end CriticalMixing.HardCoreUpper.High
