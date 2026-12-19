import CriticalMixing.Entropy.Near
import CriticalMixing.HardCore.Upper.TheoremB
import CriticalMixing.HardCore.Upper.Entropy.FixedTime
import CriticalMixing.HardCore.Upper.Entropy.WeightedSplit

/-!
# Entropy dissipation at small divergence for the hard-core model
-/

noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.HardCoreUpper

def LinearMarginals : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (ℓ : V → ℝ) (ξ : (V → Bool) → ℝ), Sys G d ℓ 1 → SubLaw (hcW G ℓ) ξ →
      ∑ i, berKL (occ ξ i) (occ (hc G ℓ) i) ≤ C * (√(NN V d) * kl ξ (hc G ℓ))

theorem linearMarginals (h₁ : LargeMarginals) (h₃ : InfluenceBound)
    (h₄ : MarginalBounds) : LinearMarginals := by
  obtain ⟨b, C, hb, hb1, hC, h⟩ := nearInfluence
  obtain ⟨B, K, _, hK, hW⟩ := weighted_window h₁ h₃ h₄ hC
  refine ⟨K / b, by positivity, ?_⟩
  intro V _ _ G d ℓ ξ hS hξ
  let r := b / √(NN V d)
  have hs : 1 ≤ √(NN V d) := Real.one_le_sqrt.mpr (NN_ge_one V d)
  have hs0 : 0 < √(NN V d) := by linarith
  have hr : 0 < r := div_pos hb hs0
  have hr1 : r ≤ 1 := (div_le_one hs0).mpr (hb1.trans hs)
  have hΦ : ∀ f : V → ℝ, (∀ v, |f v| ≤ r / 2) → ∀ i,
      Phi G unifOrd (fld ℓ f) (Fintype.card V) (∅, i) ≤ C / r := by
    intro f hf i
    refine h V G d _ r hr le_rfl ?_ _ _
    refine ⟨hS.two_le, hS.degree_le, fld_nonneg hS.nonneg f, fun v => ?_⟩
    have h1 : Real.exp (f v) ≤ Real.exp r := Real.exp_le_exp.mpr
      ((le_of_abs_le (hf v)).trans (by linarith))
    rw [mul_comm (Real.exp r)]
    exact mul_le_mul (hS.le_lamC _) h1 (Real.exp_pos _).le (ent_lamC_pos hS.two_le).le
  refine (hW V G d ℓ ξ r hr hr1 hS hΦ hξ).2.2.trans_eq ?_
  unfold r
  rw [div_div_eq_mul_div]
  ring

/-- Averaging the estimate over the conditional hard-core laws costs no extra
power of the effective volume. -/
theorem linearDecay (h₁ : LinearMarginals) (h₂ : EntropyCurve) (h₃ : PosteriorBridge) :
    InitialDecay (fun N H => √N * H) := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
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
      recE ν t (rt t) fun Y => C₁ * (√(NN V d) * Dy Y) := by
    refine recE_mono hν.nonneg ht.le ht1 hr fun X S E hX => ?_
    have hb := bridge_of h₃ hS hν hr X S E hX
    have hSa : Sys G d (act G lam (rt t) (obs X S E)) 1 :=
      (act_sys (r := rt t) hS (obs X S E)).weaken (by
        rw [one_mul]; exact Real.exp_le_one_iff.2 (by linarith))
    have h := h₁ V G d _ _ hSa hb.sub
    rw [hb.kl_eq] at h
    rw [hb.marg_eq]
    exact h
  rw [recE_mul, recE_mul, hF] at h1
  have hF0 : 0 ≤ FF G lam ν t := by
    have := recE_mono (f := fun _ => 0) (g := Dy) hν.nonneg ht.le ht1 hr hDy
    rwa [recE_const hν.toIsLaw] at this
  have h4 : 1 + C₂ * del t ≤ 1 + C₂ := by
    have := mul_le_of_le_one_right hC₂.le (ent_del_le_one ht ht1); linarith
  have h5 : 0 ≤ 1 + C₂ * del t := by have := (ent_del_pos ht ht1).le; positivity
  have h6 : 0 ≤ C₁ * (√(NN V d) * FF G lam ν t) := by positivity
  calc -D' ≤ _ := hle
    _ ≤ (1 + C₂ * del t) * (C₁ * (√(NN V d) * FF G lam ν t)) :=
        mul_le_mul_of_nonneg_left h1 h5
    _ ≤ (1 + C₂) * (C₁ * (√(NN V d) * FF G lam ν t)) :=
        mul_le_mul_of_nonneg_right h4 h6
    _ = _ := by ring

theorem linearDissipation_of (h0 : EntropyCurve)
    (h4 : InitialDecay (fun N H => √N * H)) (h5 : SharpDecay) (h6 : FixedTimeEntropy) :
    DissipationAt (fun N _ => 1 / √N) := by
  refine dissipationAt_of (B := fun N H => √N * H) ?_ ?_ ?_ h0 h4 h5 h6
  · intro N _ x y _ h
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N)
  · intro N H hN hH
    have hn : 1 ≤ √N := Real.one_le_sqrt.mpr hN
    have hn0 : 0 < √N := by linarith
    exact ⟨by positivity, (div_le_one hn0).mpr hn⟩
  · intro N H C c hN hH hC hc hcC
    have hp : 0 < √N := Real.sqrt_pos.mpr (by linarith)
    calc
      _ = C * c * H := by field_simp
      _ ≤ H / 2 := by nlinarith

end CriticalMixing.HardCoreUpper
