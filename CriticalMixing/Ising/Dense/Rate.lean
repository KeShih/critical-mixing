import CriticalMixing.Ising.Polynomial
import CriticalMixing.Ising.Upper.Recursion.MeanResponse
import CriticalMixing.Ising.Upper.Influence.Scalar
import CriticalMixing.Ising.Upper.LocalBounds
import CriticalMixing.Core.Recursion

/-!
# The dense antiferromagnetic scale

The largest eigenvalue of a negative simple adjacency matrix is at most
`n / 2`. The corresponding subcritical scale becomes visible when the
degree exceeds half the number of vertices by more than order `√n`.
-/

noncomputable section
namespace CriticalMixing

namespace IsingDense
open IsingUpper

def gap (n Δ : ℕ) : ℝ := max (√(n : ℝ))⁻¹ (1 - (n : ℝ) / (2 * Δ))

variable {n Δ : ℕ}

lemma scale_one (hΔ : 3 ≤ Δ) (hn : 2 * Δ ≤ n) : antiScale n Δ = 1 := by
  have hd : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h : 2 * (Δ : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) / (2 * Δ) := (one_le_div (by positivity)).2 h
  exact max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr h1)).trans
    zero_le_one)

lemma rate_small (hΔ : 3 ≤ Δ) (hn : 2 * Δ ≤ n) :
    antiRate n Δ = (n : ℝ) ^ (3 / 2 : ℝ) := by
  simp [antiRate, scale_one hΔ hn]

lemma scale_pos (n Δ : ℕ) : 0 < antiScale n Δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma scale_log_nonneg (n Δ : ℕ) : 0 ≤ Real.log (antiScale n Δ) :=
  Real.log_nonneg (le_max_left _ _)

lemma gap_pos (h : 0 < n) (Δ : ℕ) : 0 < gap n Δ := by
  unfold gap
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma gap_le_half (hΔ : 3 ≤ Δ) (hn : Δ < n) : gap n Δ ≤ 1 / 2 := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hd : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd' : (Δ : ℝ) ≤ n := by exact_mod_cast hn.le
  refine max_le ?_ ?_
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((Real.le_sqrt (by norm_num) (by positivity)).2
      (by linarith))
  · have h' : 1 / 2 ≤ (n : ℝ) / (2 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith

lemma scale_eq (h : 0 < n) (Δ : ℕ) : antiScale n Δ = gap n Δ * √(n : ℝ) := by
  have hp : 0 < √(n : ℝ) := by positivity
  rw [gap, mul_comm, mul_max_of_nonneg _ _ hp.le, mul_inv_cancel₀ hp.ne', antiScale]

lemma rate_eq (h : 0 < n) (Δ : ℕ) :
    antiRate n Δ = n / gap n Δ * (1 + Real.log (antiScale n Δ)) := by
  have hp := gap_pos h Δ
  have hn : 0 < √(n : ℝ) := by positivity
  rw [antiRate, rpow_three_halves (Nat.cast_nonneg _), scale_eq h]
  field_simp

lemma rate_le (h : 0 < n) (Δ : ℕ) : antiRate n Δ ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hp := scale_pos n Δ
  rw [antiRate, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hp]) (by positivity)

lemma rate_pos (h : 0 < n) (Δ : ℕ) : 0 < antiRate n Δ := by
  have hp := scale_pos n Δ
  have hlog := scale_log_nonneg n Δ
  unfold antiRate
  positivity

lemma beta_bounds (hΔ : 3 ≤ Δ) :
    1 ≤ betaC Δ * Δ ∧ betaC Δ * Δ ≤ 3 ∧ betaC Δ * Δ ≤ 1 + 6 / Δ := by
  have hd : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h0 : 0 < (Δ : ℝ) - 2 := by linarith
  have h1 : 0 < (Δ : ℝ) - 1 := by linarith
  have hb := betaC_nonneg hΔ
  have h2 : 1 ≤ betaC Δ * ((Δ : ℝ) - 1) := by
    have h := Influence.tanh_lip (betaC Δ) 0
    rw [Real.tanh_zero, sub_zero, sub_zero, abs_of_nonneg hb, tanh_betaC hΔ,
      abs_of_pos (inv_pos.mpr h1), ← one_div, div_le_iff₀ h1] at h
    exact h
  have h3 : betaC Δ * ((Δ : ℝ) - 2) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (Δ : ℝ) / (Δ - 2))
    have : Real.log ((Δ : ℝ) / (Δ - 2)) + 1 ≤ (Δ : ℝ) / (Δ - 2) := by linarith
    rw [le_div_iff₀ h0] at this
    rw [betaC]
    linarith
  have h4 : betaC Δ ≤ 1 := by nlinarith
  have h5 : betaC Δ * Δ ≤ 3 := by linarith
  refine ⟨by linarith, h5, ?_⟩
  have h6 : 2 * betaC Δ ≤ 6 / Δ := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma dense_beta (hΔ : 3 ≤ Δ) (h : 0 < n) (hn : n < 2 * Δ) :
    betaC Δ * n ≤ 6 ∧ betaC Δ * Δ - 1 ≤ 12 / (n : ℝ) := by
  have hN : 0 < (n : ℝ) := by positivity
  have hd : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h' : (n : ℝ) < 2 * Δ := by exact_mod_cast hn
  obtain ⟨_, h3, h6⟩ := beta_bounds hΔ
  have h7 := mul_le_mul_of_nonneg_left h'.le (betaC_nonneg hΔ)
  have h8 : 6 / (Δ : ℝ) ≤ 12 / n := by
    rw [div_le_div_iff₀ (by positivity) hN]
    linarith
  exact ⟨by linarith, by linarith⟩

lemma spectral_gap (hΔ : 3 ≤ Δ) (hn : Δ < n) (hs : 24 < antiScale n Δ) :
    betaC Δ * n ≤ 6 ∧ gap n Δ / 2 ≤ 1 - betaC Δ * n / 2 := by
  have hn0 : 0 < n := by omega
  have hn' : n < 2 * Δ := lt_of_not_ge fun h => by rw [scale_one hΔ h] at hs; norm_num at hs
  have hd : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hN : 0 < (n : ℝ) := by positivity
  have hD : (n : ℝ) < 2 * Δ := by exact_mod_cast hn'
  have hsqrt : √(n : ℝ) ≤ n := by
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.sqrt_le_left hN.le]
    nlinarith
  have hs0 : 0 < √(n : ℝ) := by positivity
  obtain ⟨h6, h12⟩ := dense_beta hΔ hn0 hn'
  refine ⟨h6, ?_⟩
  rw [scale_eq hn0] at hs
  have hb : (√(n : ℝ))⁻¹ < gap n Δ := by
    rw [← one_div, div_lt_iff₀ hs0]; linarith
  have he : gap n Δ = 1 - (n : ℝ) / (2 * Δ) :=
    max_eq_right (lt_of_not_ge fun hg => hb.ne (max_eq_left hg).symm).le
  have h24 : 24 / (n : ℝ) ≤ gap n Δ := by
    rw [div_le_iff₀ hN]
    exact hs.le.trans (mul_le_mul_of_nonneg_left hsqrt (gap_pos hn0 Δ).le)
  have h8 : betaC Δ * n / 2 ≤ (n : ℝ) / (2 * Δ) + 12 / n := by
    have h9 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ (n : ℝ) / (2 * Δ))
    have h10 : (n : ℝ) / (2 * Δ) ≤ 1 := (div_le_one (by positivity)).mpr hD.le
    have h11 := h9.trans (mul_le_of_le_one_left (by positivity) h10)
    have e : (n : ℝ) / (2 * Δ) * (betaC Δ * Δ - 1) =
        betaC Δ * n / 2 - n / (2 * Δ) := by field_simp
    rw [e] at h11
    linarith
  rw [show (24 : ℝ) / n = 2 * (12 / n) by ring] at h24
  linarith

end IsingDense
end CriticalMixing
