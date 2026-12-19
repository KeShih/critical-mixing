import CriticalMixing.HardCore.Upper.Setup

/-!
# Basic facts on hard-core laws with vertex-dependent activities
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem hcW_nonneg (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (σ : V → Bool) :
    0 ≤ hcW G ℓ σ := by
  unfold hcW
  split_ifs
  · exact Finset.prod_nonneg fun v _ => by split_ifs <;> [exact hℓ v; exact zero_le_one]
  · exact le_rfl

/-- The empty configuration has weight one. -/
theorem hcW_empty (G : SimpleGraph V) (ℓ : V → ℝ) : hcW G ℓ (fun _ => false) = 1 := by
  simp [hcW, Indep]

theorem sum_hcW_pos (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) : 0 < ∑ σ, hcW G ℓ σ :=
  Finset.sum_pos' (fun σ _ => hcW_nonneg G hℓ σ)
    ⟨fun _ => false, Finset.mem_univ _, by rw [hcW_empty]; exact one_pos⟩

theorem hc_isLaw (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) : IsLaw (hc G ℓ) where
  nonneg σ := div_nonneg (hcW_nonneg G hℓ σ) (sum_hcW_pos G hℓ).le
  sum_eq_one := by
    simp only [hc, gibbs, ← Finset.sum_div]
    exact div_self (sum_hcW_pos G hℓ).ne'

theorem hc_eq_zero (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (σ : V → Bool) :
    hc G ℓ σ = 0 ↔ hcW G ℓ σ = 0 := by
  simp [hc, gibbs, (sum_hcW_pos G hℓ).ne']

theorem hcW_fld (G : SimpleGraph V) (ℓ h : V → ℝ) (σ : V → Bool) :
    hcW G (fld ℓ h) σ = hcW G ℓ σ * Real.exp (∑ i, h i * Shared.occ σ i) := by
  unfold hcW
  split_ifs
  · rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : σ v = true <;> simp [hv, fld, Shared.occ]
  · rw [zero_mul]

/-- A field tilt of a hard-core law is the hard-core law with the tilted activities. -/
theorem tilt_hc (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (h : V → ℝ) :
    Shared.tilt (hc G ℓ) h = hc G (fld ℓ h) := by
  have hZ := (sum_hcW_pos G hℓ).ne'
  funext σ
  have e : ∀ τ, hc G ℓ τ * Real.exp (∑ i, h i * Shared.occ τ i) =
      hcW G (fld ℓ h) τ / ∑ τ', hcW G ℓ τ' := fun τ => by
    rw [hcW_fld, hc, gibbs, div_mul_eq_mul_div]
  simp only [Shared.tilt, gibbs, e, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hZ]
  rfl

end CriticalMixing.HardCoreUpper
