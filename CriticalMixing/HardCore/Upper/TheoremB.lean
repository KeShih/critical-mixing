import CriticalMixing.HardCore.Upper.Interfaces
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Theorem B from (3.4)-(3.6)

The end of Section 3.2. The entropy curve `F` decreases from `H`. By (3.4) it is still at least `H / 2`
at `s = c₀ min(1, √(H / N))`, by (3.5) the function `t F(t) exp(C / log(e/t))` increases, and by
(3.6) its value at a fixed time is at most a constant times the dissipation.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

theorem one_le_log_inv {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 1 ≤ 1 - Real.log t := by
  linarith [Real.log_nonpos h0.le h1]

/-- The integrating factor `exp (C / log (e / t))`. -/
theorem hasDerivAt_intFactor (C : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    HasDerivAt (fun s => Real.exp (C * (1 - Real.log s)⁻¹))
      (Real.exp (C * (1 - Real.log t)⁻¹) * (C * del t / t)) t := by
  have hL : 1 - Real.log t ≠ 0 := by linarith [one_le_log_inv h0 h1]
  have h := ((((Real.hasDerivAt_log h0.ne').const_sub 1).inv hL).const_mul C).exp
  refine h.congr_deriv ?_
  rw [del]
  simp only [Pi.inv_apply, neg_neg]
  field_simp

/-- A function with `-F' ≤ M` on `(0, s)` loses at most `M s`. -/
theorem loss_le {F : ℝ → ℝ} {s M : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn F (Set.Icc 0 s))
    (hd : ∀ t, 0 < t → t < s → ∃ D, HasDerivAt F D t ∧ -D ≤ M) : F 0 - F s ≤ M * s := by
  have h := (convex_Icc (0 : ℝ) s).mul_sub_le_image_sub_of_le_deriv hc
    (fun t ht => by
      rw [interior_Icc] at ht
      obtain ⟨D, hD, _⟩ := hd t ht.1 ht.2
      exact hD.differentiableAt.differentiableWithinAt)
    (C := -M) (fun t ht => by
      rw [interior_Icc] at ht
      obtain ⟨D, hD, hM⟩ := hd t ht.1 ht.2
      rw [hD.deriv]; linarith)
    0 (Set.left_mem_Icc.2 hs) s (Set.right_mem_Icc.2 hs) hs
  linarith

/-- Integration of (3.5). -/
theorem mul_curve_le {F : ℝ → ℝ} {C s T : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hsT : s ≤ T) (hT : T ≤ 1)
    (hF : 0 ≤ F s) (hFT : 0 ≤ F T)
    (hd : ∀ t, 0 < t → t ≤ T → ∃ D, HasDerivAt F D t ∧ -D ≤ (1 + C * del t) / t * F t) :
    s * F s ≤ T * F T * Real.exp C := by
  let P : ℝ → ℝ := fun t => t * F t * Real.exp (C * (1 - Real.log t)⁻¹)
  have hP : ∀ t, 0 < t → t ≤ T → ∃ D, HasDerivAt P D t ∧ 0 ≤ D := by
    intro t h0 h1
    obtain ⟨D, hD, hle⟩ := hd t h0 h1
    refine ⟨_, ((hasDerivAt_id t).mul hD).mul (hasDerivAt_intFactor C h0 (h1.trans hT)), ?_⟩
    have e : (1 * F t + id t * D) * Real.exp (C * (1 - Real.log t)⁻¹) +
        (id t * F t) * (Real.exp (C * (1 - Real.log t)⁻¹) * (C * del t / t)) =
        Real.exp (C * (1 - Real.log t)⁻¹) * (t * ((1 + C * del t) / t * F t + D)) := by
      simp only [id]; field_simp; ring
    have h2 : 0 ≤ t * ((1 + C * del t) / t * F t + D) := mul_nonneg h0.le (by linarith)
    have := mul_nonneg (Real.exp_pos (C * (1 - Real.log t)⁻¹)).le h2
    simpa only [Pi.mul_apply, e] using this
  have hmono : MonotoneOn P (Set.Icc s T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s T) ?_ ?_ ?_
    · intro t ht
      obtain ⟨D, hD, _⟩ := hP t (hs.trans_le ht.1) ht.2
      exact hD.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, _⟩ := hP t (hs.trans ht.1) ht.2.le
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, h⟩ := hP t (hs.trans ht.1) ht.2.le
      rw [hD.deriv]; exact h
  have h := hmono (Set.left_mem_Icc.2 hsT) (Set.right_mem_Icc.2 hsT) hsT
  have hLs := one_le_log_inv hs (hsT.trans hT)
  have hLT := one_le_log_inv (hs.trans_le hsT) hT
  have h1 : s * F s ≤ P s :=
    le_mul_of_one_le_right (mul_nonneg hs.le hF)
      (Real.one_le_exp (mul_nonneg hC (inv_nonneg.2 (by linarith))))
  have h2 : P T ≤ T * F T * Real.exp C := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (hs.le.trans hsT) hFT)
    exact mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ hLT)
  linarith

theorem NN_ge_one (V : Type) [Fintype V] (d : ℕ) : 1 ≤ NN V d := by
  unfold NN; have : 0 ≤ (Fintype.card V : ℝ) / d := by positivity
  linarith

/-- The choice of the time `s`: the bound (3.4) loses at most half of the entropy. -/
theorem half_le {H N C c₀ : ℝ} (hH : 0 ≤ H) (hN : 1 ≤ N) (hC : 0 < C) (hc : 0 < c₀)
    (hcC : 4 * C * c₀ ≤ 1) : C * (H + √(N * H)) * (c₀ * min 1 √(H / N)) ≤ H / 2 := by
  set x := min 1 √(H / N)
  have hN0 : 0 < N := by linarith
  have hx0 : 0 ≤ x := le_min zero_le_one (Real.sqrt_nonneg _)
  have hx1 : x ≤ 1 := min_le_left _ _
  have hx2 : √N * x ≤ √H := by
    calc √N * x ≤ √N * √(H / N) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)
      _ = √H := by rw [← Real.sqrt_mul hN0.le]; congr 1; field_simp
  calc C * (H + √(N * H)) * (c₀ * x) = C * c₀ * (H * x + √N * x * √H) := by
        rw [Real.sqrt_mul hN0.le]; ring
    _ ≤ C * c₀ * (H * 1 + √H * √H) := by gcongr
    _ = C * c₀ * (2 * H) := by rw [Real.mul_self_sqrt hH]; ring
    _ ≤ H / 2 := by nlinarith

def InitialDecay (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
    ∀ t D : ℝ, 0 < t → t ≤ T → HasDerivAt (FF G lam ν) D t →
      -D ≤ C * B (NN V d) (FF G lam ν t)

def DissipationAt (R : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (lam : V → ℝ) (ν : (V → Bool) → ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
      c * kl ν (hc G lam) * R (NN V d) (kl ν (hc G lam)) ≤ diss (hcW G lam) ν

/-- The same integrating factor applies to each initial derivative estimate.
The function R is the pin density scale at which half the entropy remains. -/
theorem dissipationAt_of {B R : ℝ → ℝ → ℝ}
    (hB : ∀ N, 1 ≤ N → ∀ x y, 0 ≤ x → x ≤ y → B N x ≤ B N y)
    (hR : ∀ N H, 1 ≤ N → 0 < H → 0 < R N H ∧ R N H ≤ 1)
    (hhalf : ∀ N H C c : ℝ, 1 ≤ N → 0 < H → 0 < C → 0 < c → 4 * C * c ≤ 1 →
      C * B N H * (c * R N H) ≤ H / 2)
    (h0 : EntropyCurve) (h4 : InitialDecay B) (h5 : SharpDecay) (h6 : FixedTimeEntropy) :
    DissipationAt R := by
  obtain ⟨_, T₀, _, hT₀, hT₀4, h0⟩ := h0
  obtain ⟨C₁, T₁, hC₁, hT₁, h4⟩ := h4
  obtain ⟨C₂, T₂, hC₂, hT₂, h5⟩ := h5
  set T := min T₀ (min T₁ T₂)
  have hT : 0 < T := lt_min hT₀ (lt_min hT₁ hT₂)
  have hTT₀ : T ≤ T₀ := min_le_left _ _
  have hTT₁ : T ≤ T₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hTT₂ : T ≤ T₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₃, hC₃, h6⟩ := h6 T hT (hTT₀.trans_lt hT₀4)
  set c₀ := min T (1 / (4 * C₁))
  have hc₀ : 0 < c₀ := lt_min hT (by positivity)
  have hc₀C : 4 * C₁ * c₀ ≤ 1 := by
    calc 4 * C₁ * c₀ ≤ 4 * C₁ * (1 / (4 * C₁)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 := by field_simp
  refine ⟨c₀ / (2 * T * Real.exp C₂ * C₃), by positivity, ?_⟩
  intro V _ _ G d lam ν hS hν
  obtain ⟨hF0, hcont, hder⟩ := h0 V G d lam ν hS hν
  have h4 := h4 V G d lam ν hS hν
  have h5 := h5 V G d lam ν hS hν
  have h6 := h6 V G d lam ν hS hν
  set F := FF G lam ν
  set H := kl ν (hc G lam)
  set N := NN V d
  have hN : 1 ≤ N := NN_ge_one V d
  have hnn : ∀ t, 0 ≤ t → t ≤ T₀ → 0 ≤ F t := fun t a b => (hder.1 t a b)
  have hH : 0 ≤ H := hF0 ▸ hnn 0 le_rfl hT₀.le
  have hanti : AntitoneOn F (Set.Icc 0 T₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₀) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, _⟩ := hder.2 t ht.1 ht.2.le
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, h, _⟩ := hder.2 t ht.1 ht.2.le
      rw [hD.deriv]; exact h
  have hle : ∀ t, 0 ≤ t → t ≤ T₀ → F t ≤ H := fun t a b =>
    hF0 ▸ hanti (Set.left_mem_Icc.2 hT₀.le) ⟨a, b⟩ a
  have hdiss : 0 ≤ diss (hcW G lam) ν :=
    nonneg_of_mul_nonneg_right ((hnn T hT.le hTT₀).trans h6) hC₃
  rcases hH.eq_or_lt with hH0 | hHpos
  · rw [← hH0, mul_zero, zero_mul]; exact hdiss
  set x := R N H
  obtain ⟨hx0,hx1⟩ := hR N H hN hHpos
  set s := c₀ * x
  have hs0 : 0 < s := mul_pos hc₀ hx0
  have hsT : s ≤ T := (mul_le_of_le_one_right hc₀.le hx1).trans (min_le_left _ _)
  have hloss : F 0 - F s ≤ C₁ * B N H * s := by
    refine loss_le hs0.le (hcont.mono (Set.Icc_subset_Icc_right (hsT.trans hTT₀))) ?_
    intro t a b
    have hb : t ≤ T := b.le.trans hsT
    obtain ⟨D, hD, _⟩ := hder.2 t a (hb.trans hTT₀)
    have hFt := hle t a.le (hb.trans hTT₀)
    exact ⟨D, hD, (h4 t D a (hb.trans hTT₁) hD).trans
      (mul_le_mul_of_nonneg_left (hB N hN _ H (hnn t a.le (hb.trans hTT₀)) hFt) hC₁.le)⟩
  have hhalf : H / 2 ≤ F s := by
    have : C₁ * B N H * s ≤ H / 2 := hhalf N H C₁ c₀ hN hHpos hC₁ hc₀ hc₀C
    rw [hF0] at hloss
    linarith
  have hmul := mul_curve_le hC₂.le hs0 hsT (by linarith) (hnn s hs0.le (hsT.trans hTT₀))
    (hnn T hT.le hTT₀) (fun t a b => by
      obtain ⟨D, hD, _⟩ := hder.2 t a (b.trans hTT₀)
      exact ⟨D, hD, h5 t D a (b.trans hTT₂) hD⟩)
  have key : s * (H / 2) ≤ T * (C₃ * diss (hcW G lam) ν) * Real.exp C₂ :=
    (mul_le_mul_of_nonneg_left hhalf hs0.le).trans (hmul.trans (by gcongr))
  have e : c₀ / (2 * T * Real.exp C₂ * C₃) * H * x =
      s * (H / 2) / (T * C₃ * Real.exp C₂) := by simp only [s]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- Nonlinear entropy dissipation for vertex-dependent activities. -/
theorem generalDissipation_of (h0 : EntropyCurve) (h4 : RoughDecay) (h5 : SharpDecay)
    (h6 : FixedTimeEntropy) : GeneralDissipation := by
  refine dissipationAt_of (B := fun N H => H + √(N * H)) (R := fun N H => min 1 √(H / N))
    ?_ ?_ ?_ h0 h4 h5 h6
  · intro N hN x y hx hxy
    have : 0 ≤ N := by linarith
    gcongr
  · intro N H hN hH
    have : 0 < N := by linarith
    exact ⟨lt_min one_pos (Real.sqrt_pos.2 (by positivity)), min_le_left _ _⟩
  · intro N H C c hN hH hC hc hcC
    exact half_le hH.le hN hC hc hcC

theorem lambdaC_succ (d : ℕ) : lambdaC (d + 1) = lamC d := by
  simp only [lambdaC, lamC, Nat.add_sub_cancel]
  push_cast
  congr 2 <;> ring

theorem hardCoreWeight_eq {V : Type} [Fintype V] (lam : ℝ) (G : SimpleGraph V) :
    hardCoreWeight lam G = hcW G fun _ => lam := by
  funext σ
  simp only [hardCoreWeight, hcW, Indep]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem lamC_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ lamC d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_nonneg (by positivity) (pow_nonneg (by linarith) _)

end CriticalMixing.HardCoreUpper
