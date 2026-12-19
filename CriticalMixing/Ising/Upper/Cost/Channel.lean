import CriticalMixing.Core.Entropy
import CriticalMixing.Ising.Upper.Basic

/-!
# Observations lower the single-site entropies

`siteEnt w ξ i` is homogeneous of degree one in `ξ` and of degree zero in `w`, so it makes sense for an
unnormalized input `ξ`. An observation with likelihoods `ℓ y` multiplies both `w` and `ξ` by `ℓ y`, and
`siteEnt_channel` says that the total single-site entropy after the observation is at most the one
before. The pins `X_S` are one such observation, see `siteEnt_pins`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V]

theorem siteEnt_smul_weight {c : ℝ} (hc : c ≠ 0) (w ξ : (V → Bool) → ℝ) (i : V) :
    siteEnt (fun σ => c * w σ) ξ i = siteEnt w ξ i := by
  have : upd (fun σ => c * w σ) i ξ = upd w i ξ := by
    funext τ
    simp only [upd]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hc]
  rw [siteEnt, siteEnt, this]

theorem siteEnt_smul (c : ℝ) (w ξ : (V → Bool) → ℝ) (i : V) :
    siteEnt w (fun σ => c * ξ σ) i = c * siteEnt w ξ i := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [siteEnt, kl]
  have : upd w i (fun σ => c * ξ σ) = fun σ => c * upd w i ξ σ := by
    funext τ
    simp only [upd]
    rw [← Finset.mul_sum, mul_assoc]
  simp only [siteEnt, this, kl]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_div_mul_left _ _ hc, mul_assoc]

/-- One outcome of an observation. -/
theorem siteEnt_outcome {w ξ ℓ : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (hξ : ∀ σ, 0 ≤ ξ σ)
    (hs : ∀ σ, w σ = 0 → ξ σ = 0) (hℓ : ∀ σ, 0 ≤ ℓ σ) (i : V) :
    siteEnt (fun σ => ℓ σ * w σ) (fun σ => ℓ σ * ξ σ) i ≤
      ∑ σ, ℓ σ * ξ σ * Real.log (ξ σ / upd w i ξ σ) - ∑ σ, ℓ σ * ξ σ + ∑ σ, ℓ σ * upd w i ξ σ := by
  set w' : (V → Bool) → ℝ := fun σ => ℓ σ * w σ with hw'
  set ξ' : (V → Bool) → ℝ := fun σ => ℓ σ * ξ σ with hξ'
  have hw0 : ∀ σ, 0 ≤ w' σ := fun σ => mul_nonneg (hℓ σ) (hw σ)
  have hξ0 : ∀ σ, 0 ≤ ξ' σ := fun σ => mul_nonneg (hℓ σ) (hξ σ)
  have hs' : ∀ σ, w' σ = 0 → ξ' σ = 0 := fun σ h => by
    rcases mul_eq_zero.1 h with h | h
    · simp [hξ', h]
    · simp [hξ', hs σ h]
  have hupd : ∀ σ, 0 ≤ upd w i ξ σ := fun σ =>
    mul_nonneg (Finset.sum_nonneg fun b _ => hξ _)
      (div_nonneg (hw _) (Finset.sum_nonneg fun b _ => hw _))
  have hlast : 0 ≤ ∑ σ, ℓ σ * upd w i ξ σ :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hℓ σ) (hupd σ)
  rcases (Finset.sum_nonneg fun σ (_ : σ ∈ univ) => hw0 σ).eq_or_lt with h0 | h0
  · have h1 : ∀ σ, w' σ = 0 := fun σ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hw0 σ).1 h0.symm σ (mem_univ σ)
    have h2 : ∀ σ, ℓ σ * ξ σ = 0 := fun σ => hs' σ (h1 σ)
    have e : siteEnt w' ξ' i = 0 := by
      simp [siteEnt, kl, hξ', h2]
    have a1 : ∑ σ, ξ' σ * Real.log (ξ σ / upd w i ξ σ) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [show ξ' σ = 0 from h2 σ, zero_mul]
    have a2 : ∑ σ, ξ' σ = 0 := Finset.sum_eq_zero fun σ _ => h2 σ
    change _ ≤ ∑ σ, ξ' σ * Real.log (ξ σ / upd w i ξ σ) - ∑ σ, ξ' σ + _
    rw [e, a1, a2]
    linarith
  set h : (V → Bool) → ℝ := fun σ => (∑ b, ξ (update σ i b)) * (∑ b, w' (update σ i b)) /
    ((∑ b, w (update σ i b)) * ∑ b, ξ' (update σ i b)) with hh
  have hinv : ∀ σ b, h (update σ i b) = h σ := fun σ b => by simp only [hh, update_idem]
  have key := sum_upd_mul ⟨hw0, h0⟩ hs' i h hinv
  have h3 : ∑ σ, upd w' i ξ' σ * h σ ≤ ∑ σ, ℓ σ * upd w i ξ σ := by
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h1 : w' σ = 0
    · simp only [upd, h1, zero_div, mul_zero, zero_mul]
      exact mul_nonneg (hℓ σ) (hupd σ)
    have hW' := fiber_pos hw0 i h1
    have hw1 : w σ ≠ 0 := fun h2 => h1 (by simp [hw', h2])
    have hW := fiber_pos hw i hw1
    by_cases h2 : ∑ b, ξ' (update σ i b) = 0
    · simp only [upd, h2, zero_mul]
      exact mul_nonneg (hℓ σ) (hupd σ)
    · refine le_of_eq ?_
      simp only [upd, hh]
      have e : w' σ = ℓ σ * w σ := rfl
      rw [e]
      field_simp
  have h4 : siteEnt w' ξ' i ≤ ∑ σ, (ξ' σ * Real.log (ξ σ / upd w i ξ σ) - ξ' σ + ξ' σ * h σ) := by
    rw [siteEnt, kl]
    refine Finset.sum_le_sum fun σ _ => ?_
    rcases (hξ0 σ).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    have hw1 : w' σ ≠ 0 := fun h2 => h1.ne' (hs' σ h2)
    have hℓ1 : 0 < ℓ σ := lt_of_le_of_ne (hℓ σ) fun h2 => hw1 (by simp [hw', ← h2])
    have hw2 : 0 < w σ := lt_of_le_of_ne (hw σ) fun h2 => hw1 (by simp [hw', ← h2])
    have hξ2 : 0 < ξ σ := lt_of_le_of_ne (hξ σ) fun h2 => h1.ne' (by simp [hξ', ← h2])
    have hW' := fiber_pos hw0 i hw1
    have hW := fiber_pos hw i hw2.ne'
    have hX' := fiber_pos hξ0 i h1.ne'
    have hX := fiber_pos hξ i hξ2.ne'
    have hh0 : 0 < h σ := by simp only [hh]; positivity
    have e : ξ' σ / upd w' i ξ' σ = ξ σ / upd w i ξ σ * h σ := by
      have e1 : w' σ = ℓ σ * w σ := rfl
      have e2 : ξ' σ = ℓ σ * ξ σ := rfl
      simp only [upd, hh]
      rw [e1, e2]
      field_simp
    have hu : 0 < upd w i ξ σ := by simp only [upd]; positivity
    rw [e, Real.log_mul (by positivity) hh0.ne']
    have h5 := Real.log_le_sub_one_of_pos hh0
    nlinarith [mul_le_mul_of_nonneg_left h5 h1.le]
  refine h4.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← key]
  linarith

/-- **Data processing.** An observation does not increase the single-site entropy at `i`. -/
theorem siteEnt_channel {ι : Type} [Fintype ι] {w ξ : (V → Bool) → ℝ} (hw : IsWeight w)
    (hξ : ∀ σ, 0 ≤ ξ σ) (hs : ∀ σ, w σ = 0 → ξ σ = 0) (ℓ : ι → (V → Bool) → ℝ)
    (hℓ : ∀ y σ, 0 ≤ ℓ y σ) (h1 : ∀ σ, ∑ y, ℓ y σ ≤ 1) (h2 : ∀ σ, ξ σ ≠ 0 → ∑ y, ℓ y σ = 1) (i : V) :
    ∑ y, siteEnt (fun σ => ℓ y σ * w σ) (fun σ => ℓ y σ * ξ σ) i ≤ siteEnt w ξ i := by
  have hupd : ∀ σ, 0 ≤ upd w i ξ σ := fun σ =>
    mul_nonneg (Finset.sum_nonneg fun b _ => hξ _)
      (div_nonneg (hw.nonneg _) (Finset.sum_nonneg fun b _ => hw.nonneg _))
  refine (Finset.sum_le_sum fun y _ => siteEnt_outcome hw.nonneg hξ hs (hℓ y) i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm,
    Finset.sum_comm (f := fun y σ => ℓ y σ * ξ σ), Finset.sum_comm (f := fun y σ => ℓ y σ * upd w i ξ σ)]
  have e1 : ∀ σ, ∑ y, ℓ y σ * ξ σ = ξ σ := fun σ => by
    rw [← Finset.sum_mul]
    by_cases h : ξ σ = 0
    · simp [h]
    · rw [h2 σ h, one_mul]
  have e2 : ∀ σ, ∑ y, ℓ y σ * ξ σ * Real.log (ξ σ / upd w i ξ σ) =
      ξ σ * Real.log (ξ σ / upd w i ξ σ) := fun σ => by rw [← Finset.sum_mul, e1]
  have e3 : ∑ σ, ∑ y, ℓ y σ * upd w i ξ σ ≤ ∑ σ, ξ σ := by
    have := sum_upd_mul hw hs i (fun _ => 1) fun _ _ => rfl
    simp only [mul_one] at this
    rw [← this]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (hupd σ) (h1 σ)
  simp_rw [e1, e2]
  rw [siteEnt, kl]
  linarith

theorem pinWeight_isWeight {J : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}
    {a : V → ℝ} : IsWeight (pinWeight J G S τ a) := ⟨pinWeight_nonneg, sum_pinWeight_pos⟩

theorem isingWeight_isWeight (β : ℝ) (G : SimpleGraph V) : IsWeight (isingWeight β G) :=
  ⟨fun σ => (isingWeight_pos β G σ).le,
    Finset.sum_pos (fun σ _ => isingWeight_pos β G σ) univ_nonempty⟩

/-- **Averaging over the pins**, see (4.1): pinning `X_S` is an observation. -/
theorem siteEnt_pins {ν : (V → Bool) → ℝ} (hν : ∀ σ, 0 ≤ ν σ) (β : ℝ) (G : SimpleGraph V)
    (S : Finset V) (i : V) :
    ∑ τ, ν τ * siteEnt (pinWeight (fun _ => β) G S τ 0) (pinned S ν τ) i ≤
      siteEnt (isingWeight β G) ν i := by
  set ℓ : (V → Bool) → (V → Bool) → ℝ := fun τ σ =>
    if Agree S σ τ then ν τ / margin S ν τ else 0 with hℓ
  have hm : ∀ τ, 0 ≤ margin S ν τ := fun τ => (hν τ).trans (le_margin hν τ)
  have hsum : ∀ σ, ∑ τ, ℓ τ σ = margin S ν σ / margin S ν σ := fun σ => by
    have e : margin S ν σ / margin S ν σ =
        ∑ τ, (if Agree S τ σ then ν τ else 0) / margin S ν σ := by rw [← Finset.sum_div]; rfl
    rw [e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [hℓ]
    by_cases h : Agree S σ τ
    · rw [ite_eq_left h, ite_eq_left h.symm, margin_congr h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, zero_div]
  refine le_trans (le_of_eq ?_) (siteEnt_channel (isingWeight_isWeight β G) hν
    (fun σ h => absurd h (isingWeight_pos β G σ).ne') ℓ (fun τ σ => ?_) (fun σ => ?_)
    (fun σ h => ?_) i)
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rcases (hν τ).eq_or_lt with h0 | h0
    · have : ∀ σ, ℓ τ σ = 0 := fun σ => by simp [hℓ, ← h0]
      simp [this, ← h0, siteEnt, kl]
    have hmp := margin_pos (S := S) hν h0
    have e1 : (fun σ => ℓ τ σ * isingWeight β G σ) =
        fun σ => ν τ / margin S ν τ * pinWeight (fun _ => β) G S τ 0 σ := by
      funext σ
      simp only [hℓ, pinWeight, isingWeight_eq]
      split_ifs <;> simp
    have e2 : (fun σ => ℓ τ σ * ν σ) = fun σ => ν τ * pinned S ν τ σ := by
      funext σ
      simp only [hℓ, pinned]
      split_ifs
      · ring
      · simp
    rw [e1, e2, siteEnt_smul_weight (div_pos h0 hmp).ne', siteEnt_smul]
  · simp only [hℓ]; split_ifs
    · exact div_nonneg (hν τ) (hm τ)
    · exact le_rfl
  · rw [hsum]; exact div_self_le_one _
  · rw [hsum]
    exact div_self (margin_pos hν (lt_of_le_of_ne (hν σ) (Ne.symm h))).ne'

/-- Pinsker's inequality for two nonnegative functions of equal mass. -/
theorem pinsker_mass {Ω : Type} [Fintype Ω] {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hm : ∑ x, q x = ∑ x, p x) (h : ∀ x, q x = 0 → p x = 0) :
    (∑ x, |p x - q x|) ^ 2 ≤ 4 * ((∑ x, p x) * kl p q) := by
  set n := ∑ x, p x with hn
  rcases (Finset.sum_nonneg fun x (_ : x ∈ univ) => hp x).eq_or_lt with h0 | h0
  · have h1 : ∀ x, p x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 h0.symm x (mem_univ x)
    have h2 : ∀ x, q x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq x).1 (hm.trans h0.symm) x (mem_univ x)
    simp [h1, h2, kl]
  have hn0 : 0 < n := h0
  have l1 : IsLaw fun x => p x / n :=
    ⟨fun x => div_nonneg (hp x) hn0.le, by rw [← Finset.sum_div, ← hn, div_self hn0.ne']⟩
  have l2 : IsLaw fun x => q x / n :=
    ⟨fun x => div_nonneg (hq x) hn0.le, by rw [← Finset.sum_div, hm, div_self hn0.ne']⟩
  have h1 := tv_sq_le_kl l1 l2 fun x hx => by
    rcases div_eq_zero_iff.1 hx with hx | hx
    · simp [h x hx]
    · exact absurd hx hn0.ne'
  have e1 : tv (fun x => p x / n) (fun x => q x / n) = (∑ x, |p x - q x|) / n / 2 := by
    have : ∀ x, |p x / n - q x / n| = |p x - q x| / n := fun x => by
      rw [← sub_div, abs_div, abs_of_pos hn0]
    simp only [tv, this]
    rw [← Finset.sum_div]
  have e2 : kl (fun x => p x / n) (fun x => q x / n) = kl p q / n := by
    rw [kl, kl, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_div_div_cancel_right₀ hn0.ne']; ring
  rw [e1, e2, div_div, div_pow, div_le_div_iff₀ (by positivity) hn0] at h1
  nlinarith

/-- The update at `i` moves at most the square root of the cost at `i`. -/
theorem sum_abs_sub_upd {w ξ : (V → Bool) → ℝ} (hw : IsWeight w) (hξ : ∀ σ, 0 ≤ ξ σ)
    (hs : ∀ σ, w σ = 0 → ξ σ = 0) (i : V) :
    (∑ σ, |ξ σ - upd w i ξ σ|) ^ 2 ≤ 4 * ((∑ σ, ξ σ) * siteEnt w ξ i) := by
  refine pinsker_mass hξ (fun σ => mul_nonneg (Finset.sum_nonneg fun b _ => hξ _)
    (div_nonneg (hw.nonneg _) (Finset.sum_nonneg fun b _ => hw.nonneg _))) ?_ fun σ h => ?_
  · simpa using sum_upd_mul hw hs i (fun _ => 1) fun _ _ => rfl
  · by_contra h1
    have h2 : w σ ≠ 0 := fun h3 => h1 (hs σ h3)
    have h3 := fiber_pos hξ i h1
    have h4 := fiber_pos hw.nonneg i h2
    have h5 : 0 < w σ := lt_of_le_of_ne (hw.nonneg σ) (Ne.symm h2)
    have : 0 < upd w i ξ σ := by simp only [upd]; positivity
    exact this.ne' h

theorem siteEnt_nonneg' {w ξ : (V → Bool) → ℝ} (hw : IsWeight w) (hξ : ∀ σ, 0 ≤ ξ σ)
    (hs : ∀ σ, w σ = 0 → ξ σ = 0) (i : V) : 0 ≤ siteEnt w ξ i := by
  have h := (sq_nonneg _).trans (sum_abs_sub_upd hw hξ hs i)
  rcases (Finset.sum_nonneg fun σ (_ : σ ∈ univ) => hξ σ).eq_or_lt with h0 | h0
  · have h1 : ∀ σ, ξ σ = 0 := fun σ =>
      (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hξ σ).1 h0.symm σ (mem_univ σ)
    simp [siteEnt, kl, h1]
  · by_contra h2
    have := mul_neg_of_pos_of_neg h0 (not_le.1 h2)
    linarith

end CriticalMixing.IsingUpper.Cost
