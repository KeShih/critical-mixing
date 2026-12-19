import CriticalMixing.HardCore.Upper.Entropy.Records
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The bounds (3.4) and (3.6)

Both average a bound for the conditional hard-core laws over the record: `fixedTimeEntropy` averages
Lemma 5.3, and `roughDecay` averages the last part of Lemma 5.1 with Jensen's inequality.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

theorem ent_del_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < del t := by
  have := Real.log_nonpos h0.le h1
  have : 0 < 1 - Real.log t := by linarith
  unfold del; positivity

theorem ent_del_le_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : del t ≤ 1 := by
  have := Real.log_nonpos h0.le h1
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

theorem ent_rt_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < rt t := mul_pos h0 (ent_del_pos h0 h1)

theorem ent_rt_le_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : rt t ≤ 1 :=
  (mul_le_of_le_one_left (ent_del_pos h0 h1).le h1).trans (ent_del_le_one h0 h1)

/-- **The bound (3.6).** -/
theorem fixedTimeEntropy (h₁ : SubcriticalDissipation) (h₂ : PosteriorBridge)
    (h₃ : DataProcessing) : FixedTimeEntropy := by
  intro T hT hT4
  have hT1 : T ≤ 1 := by linarith
  obtain ⟨C, hC, h₁⟩ := h₁ (rt T) (ent_rt_pos hT hT1) (ent_rt_le_one hT hT1)
  refine ⟨C, hC, ?_⟩
  intro V _ _ G d lam ν hS hν
  refine Frem_le_of_diss h₂ h₃ hS hν hT.le hT1 (ent_rt_pos hT hT1).le hC.le fun Y ξ hξ => ?_
  have hSa := act_sys (r := rt T) hS Y
  rw [one_mul] at hSa
  exact h₁ V G d _ ξ hSa hξ

/-- **The bound (3.4).** -/
theorem roughDecay (h₁ : MarginalEntropy) (h₂ : EntropyCurve) (h₃ : PosteriorBridge) :
    RoughDecay := by
  obtain ⟨_, C₁, _, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, T, hC₂, hT, hT4, h₂⟩ := h₂
  refine ⟨(1 + C₂) * C₁, T, by positivity, hT, ?_⟩
  intro V _ _ G d lam ν hS hν t D ht htT hD
  have ht1 : t ≤ 1 := by linarith
  have hr := (ent_rt_pos ht ht1).le
  obtain ⟨_, _, _, hder⟩ := h₂ V G d lam ν hS hν
  obtain ⟨D', hD', _, hle⟩ := hder t ht htT
  rw [hD.unique hD']
  have hN : 0 < NN V d := by linarith [NN_ge_one' V d]
  set Dy : Rec V → ℝ := fun Y => kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y)
  have hDy : ∀ X S E, ν X ≠ 0 → 0 ≤ Dy (obs X S E) := fun X S E hX =>
    (bridge_of h₃ hS hν hr X S E hX).kl_nonneg
  have hF : recE ν t (rt t) Dy = FF G lam ν t := rfl
  have h1 : recE ν t (rt t) (fun Y => ∑ i, berKL (occ (post ν (rt t) Y) i)
      (occ (post (hc G lam) (rt t) Y) i)) ≤
      recE ν t (rt t) fun Y => C₁ * (Dy Y + √(NN V d * Dy Y)) := by
    refine recE_mono hν.nonneg ht.le ht1 hr fun X S E hX => ?_
    have hb := bridge_of h₃ hS hν hr X S E hX
    have hSa : Sys G d (act G lam (rt t) (obs X S E)) 1 :=
      (act_sys (r := rt t) hS (obs X S E)).weaken (by
        rw [one_mul]; exact Real.exp_le_one_iff.2 (by linarith))
    have h := (h₁ V G d _ _ hSa hb.sub).2.2
    rw [hb.kl_eq] at h
    rw [hb.marg_eq]
    exact h
  have h2 : recE ν t (rt t) (fun Y => √(NN V d * Dy Y)) ≤ √(NN V d * FF G lam ν t) := by
    have := recE_sqrt_le (f := fun Y => NN V d * Dy Y) hν.toIsLaw ht.le ht1 hr
      fun X S E hX => mul_nonneg hN.le (hDy X S E hX)
    rwa [recE_mul, hF] at this
  rw [recE_mul, recE_add, hF] at h1
  have hF0 : 0 ≤ FF G lam ν t := by
    have := recE_mono (f := fun _ => 0) (g := Dy) hν.nonneg ht.le ht1 hr hDy
    rwa [recE_const hν.toIsLaw] at this
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right h2 (FF G lam ν t)) hC₁.le)
  have h4 : 1 + C₂ * del t ≤ 1 + C₂ := by
    have := mul_le_of_le_one_right hC₂.le (ent_del_le_one ht ht1); linarith
  have h5 : 0 ≤ 1 + C₂ * del t := by have := (ent_del_pos ht ht1).le; positivity
  have h6 : 0 ≤ C₁ * (FF G lam ν t + √(NN V d * FF G lam ν t)) := by positivity
  calc -D' ≤ _ := hle
    _ ≤ (1 + C₂ * del t) * (C₁ * (FF G lam ν t + √(NN V d * FF G lam ν t))) :=
        mul_le_mul_of_nonneg_left h3 h5
    _ ≤ (1 + C₂) * (C₁ * (FF G lam ν t + √(NN V d * FF G lam ν t))) :=
        mul_le_mul_of_nonneg_right h4 h6
    _ = _ := by ring

end CriticalMixing.HardCoreUpper
