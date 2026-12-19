import CriticalMixing.HardCore.Upper.Entropy.MarginalEntropy
import CriticalMixing.Shared.CompareField

/-!
# The consequence (5.6) of the field comparison in an activity window

On the sites with `q_i ≤ B p_i` both one-site likelihood ratios are bounded, so for `R = K / r` every
field in `Shared.fieldComparison` has size at most `r / 2`. In the subcritical case the tilted law has activities at most
`e^{-r/2} λ_c`, where `SubcriticalInfluence` bounds the covariance row sums.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem unifOrd_isOrd : IsOrd (unifOrd (V := V)) := fun v => by
  have : Nonempty (Ord V) := ⟨Fintype.equivFin V⟩
  refine ⟨fun _ => by unfold unifOrd; positivity, ?_⟩
  simp [unifOrd]

theorem abs_log_le {x M : ℝ} (hM : 0 < M) (h1 : 1 / M ≤ x) (h2 : x ≤ M) :
    |Real.log x| ≤ Real.log M := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  rw [abs_le]
  refine ⟨?_, Real.log_le_log hx h2⟩
  have := Real.log_le_log (by positivity) h1
  rwa [one_div, Real.log_inv] at this

/-- The fields of the comparison are bounded by the likelihood ratios. -/
theorem ratio_log_le {p q B c u : ℝ} (hB : 0 < B) (hc : 0 < c) (hp : 0 < p) (hp1 : c ≤ 1 - p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqB : q ≤ B * p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log ((1 - u + u * (q / p)) / (1 - u + u * ((1 - q) / (1 - p))))| ≤
      Real.log (2 * (1 + B + 1 / c)) := by
  have hp' : 0 < 1 - p := hc.trans_le hp1
  have a0 : 0 ≤ q / p := by positivity
  have a1 : q / p ≤ B := by rwa [div_le_iff₀ hp]
  have b0 : 0 ≤ (1 - q) / (1 - p) := div_nonneg (by linarith) hp'.le
  have b1 : (1 - q) / (1 - p) ≤ 1 / c := by
    rw [div_le_div_iff₀ hp' hc]; nlinarith
  set a := q / p
  set b := (1 - q) / (1 - p)
  have hc' : 0 < 1 / c := by positivity
  have hua := mul_nonneg hu0 a0
  have hub := mul_nonneg hu0 b0
  have hA : 1 / 2 ≤ 1 - u + u * a := by linarith
  have hA' : 1 - u + u * a ≤ 1 + B := by nlinarith
  have hb : 1 / 2 ≤ 1 - u + u * b := by linarith
  have hb' : 1 - u + u * b ≤ 1 + 1 / c := by nlinarith
  refine abs_log_le (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- A covariance row bound for all tilts of size at most half the window controls the
sum of marginal entropies. This applies from below and at the critical activity. -/
theorem weighted_window (h₁ : LargeMarginals) (h₃ : InfluenceBound) (h₄ : MarginalBounds)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
  ∃ B C : ℝ, 2 < B ∧ 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ) (r : ℝ), 0 < r → r ≤ 1 → Sys G d ℓ 1 →
      (∀ h : V → ℝ, (∀ v, |h v| ≤ r / 2) → ∀ i,
        Phi G unifOrd (fld ℓ h) (Fintype.card V) (∅, i) ≤ C₁ / r) →
      SubLaw (hcW G ℓ) ξ →
      let q := occ ξ; let p := occ (hc G ℓ); let D := kl ξ (hc G ℓ)
      (∑ i with ℓ i ≠ 0 ∧ q i ≤ B * p i, (q i - p i) ^ 2 / ℓ i ≤ C / r * D) ∧
      (∑ i with B * p i < q i, |q i - p i| ≤ C * D) ∧
      ∑ i, berKL (q i) (p i) ≤ C / r * D := by
  obtain ⟨B, C₀, hB, hC₀, h₁⟩ := h₁
  obtain ⟨c, _, hcp, _, h₄⟩ := h₄
  have hB0 : 0 < B := by linarith
  set L : ℝ := Real.log (2 * (1 + B + 1 / c))
  have hL : 0 < L := Real.log_pos (by have : 0 < 1 / c := by positivity
                                      linarith)
  set K : ℝ := C₁ + 2 * L with hK
  have hK0 : 0 < K := by positivity
  refine ⟨B, 8 * B * K + 2 * K + C₀, hB, by positivity, ?_⟩
  intro V _ _ G d ℓ ξ r hr hr1 hS hΦ hξ q p D
  have hℓ := hS.nonneg
  have hSe : Sys G d ℓ (Real.exp 1) := hS.weaken (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hM := h₄ V G d ℓ hSe
  have hπ := hc_isLaw G hℓ
  have hp0 : ∀ i, 0 ≤ p i := ent_occ_nonneg hπ
  have hq0 : ∀ i, 0 ≤ q i := ent_occ_nonneg hξ.toIsLaw
  have hq1 : ∀ i, q i ≤ 1 := Shared.marg_le_one hξ.toIsLaw
  have hp1 : ∀ i, p i < 1 := ent_occ_lt_one G hℓ
  have hpq : ∀ i, p i = 0 → q i = 0 := occ_ac hπ (hξ.ac hℓ)
  have hD : 0 ≤ D := Shared.kl_nonneg_of_ac hξ.toIsLaw hπ (hξ.ac hℓ)
  have hbn : ∀ i, 0 ≤ berKL (q i) (p i) := fun i =>
    bernKL_nonneg (hq0 i) (hq1 i) (hp0 i) (hp1 i).le (hpq i) fun h => absurd h (hp1 i).ne
  have hlarge : ∑ i with B * p i < q i, (berKL (q i) (p i) + |q i - p i|) ≤ C₀ * D :=
    h₁ V G d ℓ ξ hS hξ
  let I : Finset V := univ.filter fun i => 0 < p i ∧ q i ≤ B * p i
  have hI : ∀ i ∈ I, 0 < p i ∧ q i ≤ B * p i := fun i hi => (Finset.mem_filter.1 hi).2
  have hR : 0 < K / r := by positivity
  have hfc := Shared.fieldComparison V (hc G ℓ) ξ hπ hξ.toIsLaw (hξ.ac hℓ) I (K / r) (1 / 2) hR
    (by norm_num) (by norm_num) (fun i hi => ⟨(hI i hi).1, hp1 i⟩) (fun u hu0 hu1 i hi => by
      set h := Shared.ratioField I (K / r) (Shared.marg (hc G ℓ)) (Shared.marg ξ) u with hh
      have hb : ∀ v, |h v| ≤ r / 2 := by
        intro v
        simp only [hh, Shared.ratioField]
        split_ifs with hv
        · rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
          have h1 := ratio_log_le hB0 hcp (hI v hv).1 (hM v).2.2.2.2 (hq0 v) (hq1 v) (hI v hv).2
            hu0 hu1.le
          refine h1.trans ?_
          have : r / 2 * (K / r) = K / 2 := by field_simp
          rw [this, hK]; linarith
        · rw [abs_zero]; positivity
      have hi0 : ℓ i ≠ 0 := fun h0 => by
        have h1 := occ_le G hℓ i
        have h2 : 0 < occ (hc G ℓ) i := (hI i hi).1
        rw [h0] at h1; linarith
      have hPhi := hΦ h hb i
      have hinf := h₃ V G (fld ℓ h) unifOrd (fld_nonneg hℓ h) unifOrd_isOrd i
        (mul_ne_zero hi0 (Real.exp_ne_zero _))
      rw [tilt_hc G hℓ]
      have hv : 0 ≤ var1 (hc G (fld ℓ h)) i :=
        mul_nonneg (ent_occ_nonneg (hc_isLaw G (fld_nonneg hℓ h)) i)
          (by linarith [ent_occ_lt_one G (fld_nonneg hℓ h) i])
      calc ∑ j ∈ I, |Shared.covar (hc G (fld ℓ h)) i j| ≤
            ∑ j, |cov (hc G (fld ℓ h)) i j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => abs_nonneg _
        _ ≤ var1 (hc G (fld ℓ h)) i * (C₁ / r) := hinf.trans (mul_le_mul_of_nonneg_left hPhi hv)
        _ ≤ K / r * var1 (hc G (fld ℓ h)) i := by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ hv
            gcongr; rw [hK]; linarith
        _ = _ := by rw [Shared.covar_self]; rfl)
  have hfc' : ∑ i ∈ I, berKL (q i) (p i) ≤ 2 * K / r * D := by
    have e : 2 * K / r * D = 2 * (K / r * D) := by ring
    change 1 / 2 * ∑ i ∈ I, berKL (q i) (p i) ≤ K / r * D at hfc
    rw [e]; linarith
  have hsmall : ∑ i with q i ≤ B * p i, berKL (q i) (p i) ≤ 2 * K / r * D := by
    refine le_of_eq_of_le (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm hfc'
    · exact Finset.mem_filter.2 ⟨mem_univ i, (hI i hi).2⟩
    · have h2 : p i = 0 := by
        by_contra h
        exact hi' (Finset.mem_filter.2 ⟨mem_univ i, (hp0 i).lt_of_ne (Ne.symm h),
          (Finset.mem_filter.1 hi).2⟩)
      rw [h2, hpq i h2]; exact bernKL_self 0
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a * D ≤ b / r * D := fun a b ha hab => by
    refine mul_le_mul_of_nonneg_right (hab.trans ?_) hD
    rw [le_div_iff₀ hr]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ i ∈ univ.filter (fun i => ℓ i ≠ 0 ∧ q i ≤ B * p i),
        (q i - p i) ^ 2 / ℓ i ≤ 4 * B * berKL (q i) (p i) := by
      intro i hi
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hi).2
      have hli : 0 < ℓ i := (hℓ i).lt_of_ne (Ne.symm h0)
      have h2 := sq_sub_le_bernKL (hq0 i) (hq1 i) (hp0 i) (hp1 i).le (hpq i)
        (fun h => absurd h (hp1 i).ne) h1 (by nlinarith [hp0 i] : p i ≤ B * p i)
      rw [div_le_iff₀ hli]
      refine h2.trans ?_
      have h3 : p i ≤ ℓ i := occ_le G hℓ i
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hB0.le (hbn i))]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ i with ℓ i ≠ 0 ∧ q i ≤ B * p i, berKL (q i) (p i) ≤ 2 * K / r * D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hbn i).trans hsmall
      exact Finset.mem_filter.2 ⟨mem_univ i, (Finset.mem_filter.1 hi).2.2⟩
    calc 4 * B * ∑ i with ℓ i ≠ 0 ∧ q i ≤ B * p i, berKL (q i) (p i) ≤
          4 * B * (2 * K / r * D) := by gcongr
      _ = 8 * B * K / r * D := by ring
      _ ≤ _ := by gcongr; linarith
  · refine (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hbn i)).trans (hlarge.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hD
    nlinarith [mul_pos hB0 hK0]
  · rw [sum_split_large p q B]
    have h3 : ∑ i with B * p i < q i, berKL (q i) (p i) ≤ C₀ * D :=
      (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (abs_nonneg _)).trans hlarge
    have h4 := hmono C₀ C₀ hC₀.le le_rfl
    have e : (8 * B * K + 2 * K + C₀) / r * D =
        8 * B * K / r * D + 2 * K / r * D + C₀ / r * D := by ring
    have h5 : 0 ≤ 8 * B * K / r * D := by positivity
    rw [e]; linarith

/-- **The consequence (5.6).** -/
theorem weightedSplit (h₁ : LargeMarginals) (h₂ : SubcriticalInfluence) (h₃ : InfluenceBound)
    (h₄ : MarginalBounds) : WeightedSplit := by
  obtain ⟨_, C₁, _, hC₁, h₂⟩ := h₂
  obtain ⟨B, C, hB, hC, h⟩ := weighted_window h₁ h₃ h₄ hC₁
  refine ⟨B, C, hB, hC, ?_⟩
  intro V _ _ G d ℓ ξ r hr hr1 hS hξ
  have hS1 : Sys G d ℓ 1 := hS.weaken (Real.exp_le_one_iff.2 (by linarith))
  refine h V G d ℓ ξ r hr hr1 hS1 ?_ hξ
  intro f hf i
  have hSh : Sys G d (fld ℓ f) (Real.exp (-r / 2)) := by
    refine ⟨hS.two_le, hS.degree_le, fld_nonneg hS.nonneg f, fun v => ?_⟩
    have h1 : Real.exp (f v) ≤ Real.exp (r / 2) := Real.exp_le_exp.2 (le_of_abs_le (hf v))
    calc fld ℓ f v ≤ Real.exp (-r) * lamC d * Real.exp (r / 2) :=
          mul_le_mul (hS.le v) h1 (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (ent_lamC_pos hS.two_le).le)
      _ = Real.exp (-r / 2) * lamC d := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  exact (h₂ V G d (fld ℓ f) unifOrd r hr hr1 hSh unifOrd_isOrd).2 (∅, i) (Fintype.card V)

end CriticalMixing.HardCoreUpper
