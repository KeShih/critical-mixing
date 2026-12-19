import CriticalMixing.Ising.Dense.Entropy
import CriticalMixing.Ising.Dense.Rate
import CriticalMixing.Ising.Dense.Decay

/-! # The upper bound throughout the dense crossover -/

noncomputable section
open scoped Classical ENNReal

namespace CriticalMixing.IsingDense
open IsingUpper

theorem sharp_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
      tmix (isingPoly (antiC Δ) G) ≤ ENNReal.ofReal (C * antiRate n Δ) := by
  have hh := @signedDissipation ⟨true⟩
  simp only [SignedDissipation, signedBeta, signJ, ite_true, neg_one_mul] at hh
  obtain ⟨u, hu, hcrit⟩ := hh
  obtain ⟨v, hv, hlinear⟩ := gap_dissipation
  obtain ⟨C, hC, hupper⟩ := antiUpper
  let A := 8 / u + 2 / (v / 2) + 2
  have hA : 0 < A := by unfold A; positivity
  refine ⟨24 * C + A, by positivity, fun n Δ hΔ hn G hG => ?_⟩
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN : (0 : ℝ) < n := by positivity
  have hs := scale_pos n Δ
  have hg := gap_pos hn0 Δ
  have hr := rate_pos hn0 Δ
  by_cases h : antiScale n Δ ≤ 24
  · refine (hupper n Δ hΔ hn G hG).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 24 * antiRate n Δ := by
      calc (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (antiScale n Δ)) :=
              le_mul_of_one_le_right (by positivity) (by linarith [scale_log_nonneg n Δ])
        _ = antiScale n Δ * antiRate n Δ := by rw [antiRate]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h hr.le
    linarith [mul_le_mul_of_nonneg_left h1 hC.le, mul_pos hA hr]
  have hx : 1 ≤ antiScale n Δ := le_max_left _ _
  obtain ⟨hsize, hgap⟩ := spectral_gap hΔ hn (not_le.mp h)
  obtain ⟨k, j, hk, hj, hk'⟩ := stage_times hn1 hu (half_pos hv) hg
    ((gap_le_half hΔ hn).trans (by norm_num)) hx
  rw [← rate_eq hn0 Δ] at hk'
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  rw [Ising.tmix_anti hΔ]
  let w := isingWeight (-betaC Δ) G
  have hw : IsWeight w := isWeight_ising _ G
  refine (tmix_le (k + j) fun σ hσ => ?_).trans ?_
  · have hrow := suppLaw_row hw hσ.ne'
    let D (m : ℕ) := kl ((glauber w ^ m) σ) (gibbs w)
    have hd (m : ℕ) : 0 ≤ D m := kl_gibbs_nonneg hw (hrow m)
    have step (m : ℕ) : D (m + 1) ≤ D m - diss w ((glauber w ^ m) σ) / n := by
      unfold D
      rw [row_succ]
      have h := kl_step hw (hrow m)
      rw [Fintype.card_fin] at h
      exact h
    refine tv_gibbs_le hw (hrow _) ?_
    rw [← scale_eq hn0 Δ] at hk
    refine two_stage hd (by positivity : 0 < u / (n * √(n : ℝ)))
      (by positivity : 0 < v / 2 * gap n Δ / n) hx ?_ ?_ hk hj
    · intro m
      refine (step m).trans (sub_le_sub_left ?_ _)
      have h1 := hcrit n Δ hΔ hn G hG _ (hrow m).toIsLaw
      change u * D m ^ (3 / 2 : ℝ) / √(n : ℝ) ≤ _ at h1
      rw [rpow_three_halves (hd m)] at h1
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h1 hN.le)
      field_simp
    · intro m
      refine (step m).trans (sub_le_sub_left ?_ _)
      have h1 := hlinear n Δ hΔ G hG _ (half_pos hg) hsize hgap _ (hrow m).toIsLaw
      change v * (gap n Δ / 2) * D m ≤ _ at h1
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h1 hN.le)
      ring
  · rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (hk'.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr.le

end CriticalMixing.IsingDense
