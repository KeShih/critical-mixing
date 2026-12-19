import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the differential inequality (2.14)

If `-H'(ρ) ≤ (1 + K ρ ^ α) / ρ · H(ρ) + L` on `(0, θ]`, then `s H(s)` is bounded on `(0, θ]` by a
constant times `H(θ) + L θ`. The leading constant one makes the integrating factor comparable to `ρ`.
-/

noncomputable section

open Set

namespace CriticalMixing.IsingUpper

theorem integrate_low {H D : ℝ → ℝ} {θ α K L : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hd : ∀ ρ, 0 < ρ → ρ ≤ θ → HasDerivAt H (D ρ) ρ)
    (hH : ∀ ρ, 0 < ρ → ρ ≤ θ → 0 ≤ H ρ)
    (hD : ∀ ρ, 0 < ρ → ρ ≤ θ → -D ρ ≤ (1 + K * ρ ^ α) / ρ * H ρ + L)
    {s : ℝ} (hs : 0 < s) (hsθ : s ≤ θ) :
    s * H s ≤ θ * Real.exp (K / α * θ ^ α) * (H θ + L * θ) := by
  set E := θ * Real.exp (K / α * θ ^ α) with hE
  have hE0 : 0 < E := by positivity
  let g : ℝ → ℝ := fun ρ => ρ * Real.exp (K / α * ρ ^ α)
  have hg : ∀ ρ, 0 < ρ → HasDerivAt g (Real.exp (K / α * ρ ^ α) * (1 + K * ρ ^ α)) ρ := by
    intro ρ hρ
    have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hρ.ne')).const_mul (K / α)).exp
    refine ((hasDerivAt_id ρ).mul h1).congr_deriv ?_
    have h2 : ρ ^ α = ρ ^ (α - 1) * ρ := by
      rw [← Real.rpow_add_one hρ.ne']; congr 1; ring
    simp only [id]
    have h3 : ρ * (Real.exp (K / α * ρ ^ α) * (K / α * (α * ρ ^ (α - 1)))) =
        Real.exp (K / α * ρ ^ α) * (K * (ρ ^ (α - 1) * ρ)) := by field_simp
    rw [h3, ← h2]; ring
  have hgle : ∀ ρ, 0 < ρ → ρ ≤ θ → g ρ ≤ E := by
    intro ρ hρ hρθ
    have : ρ ^ α ≤ θ ^ α := Real.rpow_le_rpow hρ.le hρθ hα.le
    simp only [g, hE]
    gcongr
  let Φ : ℝ → ℝ := fun ρ => g ρ * H ρ + E * L * ρ
  have hΦ : ∀ ρ, 0 < ρ → ρ ≤ θ → HasDerivAt Φ
      (Real.exp (K / α * ρ ^ α) * (1 + K * ρ ^ α) * H ρ + g ρ * D ρ + E * L) ρ := by
    intro ρ hρ hρθ
    refine (((hg ρ hρ).mul (hd ρ hρ hρθ)).add ((hasDerivAt_id ρ).const_mul (E * L))).congr_deriv ?_
    simp
  have hm : MonotoneOn Φ (Icc s θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun ρ hρ => (hΦ ρ (hs.trans_le hρ.1) hρ.2).continuousAt.continuousWithinAt)
      (fun ρ hρ => ?_) fun ρ hρ => ?_
    · have hρ' := interior_subset hρ
      exact (hΦ ρ (hs.trans_le hρ'.1) hρ'.2).differentiableAt.differentiableWithinAt
    · have hρ' := interior_subset hρ
      have h0 := hs.trans_le hρ'.1
      rw [(hΦ ρ h0 hρ'.2).deriv]
      have hg0 : 0 < g ρ := by simp only [g]; positivity
      have h1 := mul_le_mul_of_nonneg_left (hD ρ h0 hρ'.2) hg0.le
      have h2 : g ρ * ((1 + K * ρ ^ α) / ρ * H ρ + L) =
          Real.exp (K / α * ρ ^ α) * (1 + K * ρ ^ α) * H ρ + g ρ * L := by
        simp only [g]; field_simp
      have h3 := mul_le_mul_of_nonneg_right (hgle ρ h0 hρ'.2) hL
      rw [h2] at h1
      linarith
  have h1 := hm (left_mem_Icc.2 hsθ) (right_mem_Icc.2 hsθ) hsθ
  have h2 : s ≤ g s := by
    simp only [g]
    exact le_mul_of_one_le_right hs.le (Real.one_le_exp (by positivity))
  calc s * H s ≤ g s * H s := mul_le_mul_of_nonneg_right h2 (hH s hs hsθ)
    _ ≤ Φ s := by simp only [Φ]; linarith [show 0 ≤ E * L * s by positivity]
    _ ≤ Φ θ := h1
    _ = E * (H θ + L * θ) := by simp only [Φ, g, hE]; ring

/-- A bound on the slope bounds the increase of a function over an interval inside `[0, 1]`. -/
theorem le_add_of_slope {H D : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hd : ∀ ρ, HasDerivAt H (D ρ) ρ) (hD : ∀ ρ, a ≤ ρ → ρ < b → -D ρ ≤ L) :
    H a ≤ H b + L * (b - a) := by
  have hdΦ : ∀ ρ, HasDerivAt (fun ρ => H ρ + L * ρ) (D ρ + L) ρ := fun ρ =>
    ((hd ρ).add ((hasDerivAt_id ρ).const_mul L)).congr_deriv (by simp)
  have hm : MonotoneOn (fun ρ => H ρ + L * ρ) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun ρ _ => (hdΦ ρ).continuousAt.continuousWithinAt)
      (fun ρ _ => (hdΦ ρ).differentiableAt.differentiableWithinAt) fun ρ hρ => ?_
    rw [interior_Icc] at hρ
    rw [(hdΦ ρ).deriv]; linarith [hD ρ hρ.1.le hρ.2]
  have := hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at this
  linarith

end CriticalMixing.IsingUpper
