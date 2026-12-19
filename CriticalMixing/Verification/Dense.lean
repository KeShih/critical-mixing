import CriticalMixing.Verification.Signs
import CriticalMixing.Verification.Imbalance

noncomputable section
open CriticalMixing IsingDense
open scoped Classical ENNReal
namespace MixingAudit

variable {n Δ : ℕ}

lemma compare_scale (hΔ : 3 ≤ Δ) (hn : Δ < n) :
    antiScale n Δ ≤ imbalance n Δ ∧ imbalance n Δ ≤ 2 * antiScale n Δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have h1 : (Δ : ℝ) < n := by exact_mod_cast hn
  have ha : 1 ≤ antiScale n Δ := le_max_left _ _
  have hb : 1 ≤ imbalance n Δ := le_max_left _ _
  have he : √(n : ℝ) * (1 - (n : ℝ) / (2 * Δ)) =
      ((2 * (Δ : ℝ) - n) / √(n : ℝ)) * (n / (2 * (Δ : ℝ))) := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
  by_cases h : 2 * (Δ : ℝ) ≤ n
  · have hx : (2 * (Δ : ℝ) - n) / √(n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)
    refine ⟨max_le hb (he.le.trans ((mul_nonpos_of_nonpos_of_nonneg hx (by positivity)).trans
      (zero_le_one.trans hb))), max_le (by linarith) (by linarith)⟩
  have hp : 0 < (2 * (Δ : ℝ) - n) / √(n : ℝ) :=
    div_pos (sub_pos.mpr (not_le.mp h)) (by positivity)
  have hu : (n : ℝ) / (2 * Δ) ≤ 1 := (div_le_one (by positivity)).mpr (not_le.mp h).le
  have hl : 1 / 2 ≤ (n : ℝ) / (2 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨max_le hb (he.le.trans ((mul_le_of_le_one_right hp.le hu).trans
      (le_max_right _ _))), max_le (by linarith) ?_⟩
  have hs : √(n : ℝ) * (1 - (n : ℝ) / (2 * Δ)) ≤ antiScale n Δ := le_max_right _ _
  linarith only [he, hs, mul_le_mul_of_nonneg_left hl hp.le]

lemma compare_rate (hΔ : 3 ≤ Δ) (hn : Δ < n) :
    antiRate n Δ ≤ 2 * denseTime n Δ ∧ denseTime n Δ ≤ 2 * antiRate n Δ := by
  obtain ⟨hu, hl⟩ := compare_scale hΔ hn
  have ha := scale_pos n Δ
  have hb := ha.trans_le hu
  have hg := scale_log_nonneg n Δ
  have hp := Real.log_le_log ha hu
  have hq := Real.log_le_log hb hl
  rw [Real.log_mul (by norm_num) ha.ne'] at hq
  have h2 : 1 + Real.log (imbalance n Δ) ≤ 2 * (1 + Real.log (antiScale n Δ)) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [antiRate, denseTime, Real.log_mul (Real.exp_pos _).ne' hb.ne', Real.log_exp,
    rpow_three_halves (Nat.cast_nonneg _)]
  constructor
  · have h : (1 + Real.log (antiScale n Δ)) * imbalance n Δ ≤
        2 * (1 + Real.log (imbalance n Δ)) * antiScale n Δ := by
      linarith only [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 + Real.log (antiScale n Δ)),
        mul_le_mul_of_nonneg_right hp ha.le]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n * √(n : ℝ))]
  · have h : (1 + Real.log (imbalance n Δ)) * antiScale n Δ ≤
        2 * (1 + Real.log (antiScale n Δ)) * imbalance n Δ := by
      linarith only [mul_le_mul_of_nonneg_right h2 ha.le,
        mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 + Real.log (antiScale n Δ))]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n * √(n : ℝ))]

theorem denseSharp : DenseSharp := by
  obtain ⟨C, hC, upper⟩ := sharp_upper
  refine ⟨1 / 16384, 2 * C, by norm_num, by positivity, fun n Δ hΔ hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hs := compare_rate hΔ hn
  have hr : 0 < denseTime n Δ := by linarith [rate_pos (show 0 < n by omega) Δ, hs.1]
  have hB : 0 < antiC Δ := by rw [Ising.anti_eq hΔ]; positivity
  rw [show anti n Δ = isingPoly (antiC Δ) from funext anti_eq]
  constructor
  · refine fun G hG => ⟨valid_poly hB G, (first_hit (by positivity)).1 ?_⟩
    refine (upper n Δ hΔ hn G hG).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith only [mul_le_mul_of_nonneg_left hs.1 hC.le]
  obtain ⟨G, hg, hb, ht⟩ := antiOptimalLower hΔ hn
  refine ⟨G, hg, hb, fun k hk => ?_⟩
  by_contra bad
  have hmix : tmix (isingPoly (antiC Δ) G) ≤ ENNReal.ofReal (k : ℝ) :=
    (first_hit (by positivity)).2 ⟨k, le_rfl, fun x hx => le_of_not_gt fun ht' => bad ⟨x,hx,ht'⟩⟩
  have hslow : (k : ℝ) < 1 / 8192 * antiRate n Δ := by linarith [hs.2]
  exact (not_lt_of_ge (ht.trans hmix)) ((ENNReal.ofReal_lt_ofReal_iff
    ((Nat.cast_nonneg _).trans_lt hslow)).2 hslow)

end MixingAudit
