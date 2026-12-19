import CriticalMixing.HardCore.Lower.Basic

/-!
# The one-variable inequality at criticality

`(1 + s^d/(d-1))^(d+1) + λ ≤ Λ (1 + s^(d+1)/d)^d exp (-(c/(d+1)) min 1 ((s^(d+1) - 1)^4))`.
The logarithmic derivative of the quotient has the sign of `bet d s`, which has a triple zero at
`s = 1` because `1 - (d+1) s^d + d s^(d+1) = (1-s)^2 ∑_{i<d} (i+1) s^i`.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- `1 - (d+1) s^d + d s^(d+1)`. -/
def PP (d : ℕ) (s : ℝ) : ℝ := 1 - (d + 1) * s ^ d + d * s ^ (d + 1)

lemma PP_eq (d : ℕ) (s : ℝ) :
    PP d s = (1 - s) ^ 2 * ∑ i ∈ Finset.range d, ((i : ℝ) + 1) * s ^ i := by
  induction d with
  | zero => simp [PP]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]; unfold PP; push_cast; ring

lemma sum_succ_eq (d : ℕ) : ∑ i ∈ Finset.range d, ((i : ℝ) + 1) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma PP_lower {d : ℕ} {s q : ℝ} (h : ∀ i < d, q ≤ s ^ i) :
    q * (d * (d + 1) / 2) * (1 - s) ^ 2 ≤ PP d s := by
  rw [PP_eq, mul_comm, ← sum_succ_eq, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (sq_nonneg _)
  have := h i (Finset.mem_range.mp hi)
  have h0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  nlinarith

lemma PP_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ PP d s := by
  rw [PP_eq]; positivity

/-- The logarithm of the ratio of the two terms in `bet`. -/
def SS (d : ℕ) (s : ℝ) : ℝ := log s - log (d - (d - 1) * s) - d * log ((d - 1 + s ^ d) / d)

/-- The sign of the logarithmic derivative. -/
def bet (d : ℕ) (s : ℝ) : ℝ := s - ((d - 1 + s ^ d) / d) ^ d * (d - (d - 1) * s)

variable {d : ℕ}

lemma SS_hasDerivAt (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs' : ((d : ℝ) - 1) * s < d) :
    HasDerivAt (SS d)
      ((d * (d - 1) * PP d s) / (s * (d - (d - 1) * s) * (d - 1 + s ^ d))) s := by
  have h2 := two_le_cast hd
  have hY : (0 : ℝ) < d - (d - 1) * s := by linarith
  have hp : (0 : ℝ) < d - 1 + s ^ d := by
    have : 0 < s ^ d := by positivity
    linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have e1 : HasDerivAt (fun s : ℝ => (d : ℝ) - (d - 1) * s) (-((d : ℝ) - 1)) s := by
    simpa using ((hasDerivAt_id s).const_mul ((d : ℝ) - 1)).const_sub (d : ℝ)
  have e2 : HasDerivAt (fun s : ℝ => ((d : ℝ) - 1 + s ^ d) / d) ((d * s ^ (d - 1)) / d) s :=
    ((hasDerivAt_pow d s).const_add ((d : ℝ) - 1)).div_const _
  have e := ((hasDerivAt_log hs.ne').sub (e1.log hY.ne')).sub
    ((e2.log (by positivity)).const_mul (d : ℝ))
  refine e.congr_deriv ?_
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold PP
  push_cast at *
  simp only [add_sub_cancel_right] at *
  have h3 : (n : ℝ) + s ^ (n + 1) ≠ 0 := hp.ne'
  have h4 : (n : ℝ) + 1 - n * s ≠ 0 := hY.ne'
  have h5 : (n : ℝ) + 1 ≠ 0 := hd0.ne'
  have t : ((n : ℝ) + 1) * ((n + 1) * s ^ n / (n + 1) / ((n + s ^ (n + 1)) / (n + 1)))
      = (n + 1) ^ 2 * s ^ n / (n + s ^ (n + 1)) := by field_simp
  rw [t, inv_eq_one_div, div_sub_div _ _ hs.ne' h4, div_sub_div _ _ (mul_ne_zero hs.ne' h4) h3]
  congr 1
  ring

lemma SS_one (hd : 2 ≤ d) : SS d 1 = 0 := by
  have h2 := two_le_cast hd
  have h : (d : ℝ) ≠ 0 := by linarith
  simp [SS, h]

lemma exp_neg_SS (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs' : ((d : ℝ) - 1) * s < d) :
    s * exp (-SS d s) = ((d - 1 + s ^ d) / d) ^ d * (d - (d - 1) * s) := by
  have h2 := two_le_cast hd
  have hY : (0 : ℝ) < d - (d - 1) * s := by linarith
  have hp : (0 : ℝ) < (d - 1 + s ^ d) / d := by
    have : 0 < s ^ d := by positivity
    apply div_pos <;> linarith
  have e : -SS d s = log (d - (d - 1) * s) + d * log ((d - 1 + s ^ d) / d) - log s := by
    unfold SS; ring
  rw [e, exp_sub, exp_add, exp_log hY, exp_log hs, exp_natCast_mul, exp_log hp]
  field_simp

/-- `SS` beats its cubic Taylor term near `1`. -/
lemma SS_cubic (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : 1 / 2 ≤ a ^ (d + 1))
    (h2 : b ^ (d + 1) ≤ 2) (hb : ((d : ℝ) - 1) * b < d) :
    SS d a - ((d + 1) * (a - 1)) ^ 3 / 108 ≤ SS d b - ((d + 1) * (b - 1)) ^ 3 / 108 := by
  have hd2 := two_le_cast hd
  have key : MonotoneOn (fun s => SS d s - ((d + 1) * (s - 1)) ^ 3 / 108) (Set.Icc a b) := by
    have hder : ∀ s ∈ Set.Icc a b, HasDerivAt (fun s => SS d s - ((d + 1) * (s - 1)) ^ 3 / 108)
        ((d * (d - 1) * PP d s) / (s * (d - (d - 1) * s) * (d - 1 + s ^ d))
          - (d + 1) ^ 3 * (s - 1) ^ 2 / 36) s := by
      intro s hs
      have hs0 : 0 < s := ha.trans_le hs.1
      have hsb : ((d : ℝ) - 1) * s < d := by nlinarith [hs.2]
      have e1 : HasDerivAt (fun s : ℝ => ((d : ℝ) + 1) * (s - 1)) ((d : ℝ) + 1) s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul ((d : ℝ) + 1)
      have e2 := (e1.pow 3).div_const 108
      refine ((SS_hasDerivAt hd hs0 hsb).sub e2).congr_deriv ?_
      norm_num; ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs := interior_subset hs
    rw [(hder s hs).deriv, sub_nonneg]
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsb : ((d : ℝ) - 1) * s < d := by nlinarith [hs.2]
    have hY : (0 : ℝ) < d - (d - 1) * s := by linarith
    have ht1 : 1 / 2 ≤ s ^ (d + 1) := h1.trans (by gcongr; exact hs.1)
    have ht2 : s ^ (d + 1) ≤ 2 := le_trans (by gcongr; exact hs.2) h2
    have hsd : 0 < s ^ d := by positivity
    have hden : 0 < s * (d - (d - 1) * s) * (d - 1 + s ^ d) := by
      have : (0 : ℝ) < d - 1 + s ^ d := by linarith
      positivity
    rw [le_div_iff₀ hden]
    have hsq := sq_nonneg (s - 1)
    rcases le_total 1 s with h | h
    · -- `s ≥ 1`
      have hP := PP_lower (d := d) (s := s) (q := 1) (fun i _ => one_le_pow₀ h)
      have hs2 : s ≤ 2 := by
        have : s ^ 1 ≤ s ^ (d + 1) := pow_le_pow_right₀ h (by omega)
        rw [pow_one] at this; linarith
      have hsd2 : s ^ d ≤ 2 := le_trans (pow_le_pow_right₀ h (by omega)) ht2
      have hY1 : (d : ℝ) - (d - 1) * s ≤ 1 := by nlinarith
      have hD : s * (d - (d - 1) * s) * (d - 1 + s ^ d) ≤ 2 * 1 * (d + 1) := by
        exact mul_le_mul (mul_le_mul hs2 hY1 hY.le (by norm_num)) (by linarith) (by linarith)
          (by norm_num)
      calc ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (s * (d - (d - 1) * s) * (d - 1 + s ^ d))
          ≤ ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (2 * 1 * (d + 1)) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ ≤ d * (d - 1) * (1 * (d * (d + 1) / 2) * (1 - s) ^ 2) := by
            have e : d * (d - 1) * (1 * (d * (d + 1) / 2) * (1 - s) ^ 2)
              - ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (2 * 1 * (d + 1))
              = (s - 1) ^ 2 * (d + 1) * (d ^ 2 * (d - 1) / 2 - (d + 1) ^ 3 / 18) := by ring
            have h3 : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (d - 1) / 2 - (d + 1) ^ 3 / 18 := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hd2),
                mul_nonneg (mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hd2))
                  (sub_nonneg.mpr hd2)]
            have : 0 ≤ (s - 1) ^ 2 * (d + 1) * (d ^ 2 * (d - 1) / 2 - (d + 1) ^ 3 / 18) := by
              positivity
            linarith
        _ ≤ d * (d - 1) * PP d s := by
            have : (0 : ℝ) ≤ d * (d - 1) := by nlinarith
            gcongr
    · -- `s ≤ 1`
      have hP := PP_lower (d := d) (s := s) (q := 1 / 2) (fun i hi =>
        ht1.trans (pow_le_pow_of_le_one hs0.le h (by omega)))
      have hX : ((d : ℝ) + 1) * (1 - s) ≤ 1 := by
        have hb := one_add_mul_le_pow (a := 1 / s - 1) (by
          have : 0 < 1 / s := by positivity
          linarith) (d + 1)
        have h5 : (1 + (1 / s - 1)) ^ (d + 1) ≤ 2 := by
          have : (1 + (1 / s - 1)) ^ (d + 1) = 1 / s ^ (d + 1) := by
            rw [show 1 + (1 / s - 1) = 1 / s by ring, one_div_pow]
          rw [this, div_le_iff₀ (by positivity)]; linarith
        have h6 : 1 - s ≤ 1 / s - 1 := by
          have : 1 / s - 1 - (1 - s) = (1 - s) ^ 2 / s := by field_simp
          have : 0 ≤ (1 - s) ^ 2 / s := by positivity
          linarith
        have h7 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
        push_cast at hb
        nlinarith
      have hY2 : (d : ℝ) - (d - 1) * s ≤ 2 := by nlinarith
      have hsd1 : s ^ d ≤ 1 := pow_le_one₀ hs0.le h
      have hD : s * (d - (d - 1) * s) * (d - 1 + s ^ d) ≤ 1 * 2 * d := by
        exact mul_le_mul (mul_le_mul h hY2 hY.le (by norm_num)) (by linarith) (by linarith)
          (by norm_num)
      calc ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (s * (d - (d - 1) * s) * (d - 1 + s ^ d))
          ≤ ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (1 * 2 * d) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
        _ ≤ d * (d - 1) * (1 / 2 * (d * (d + 1) / 2) * (1 - s) ^ 2) := by
            have e : d * (d - 1) * (1 / 2 * (d * (d + 1) / 2) * (1 - s) ^ 2)
              - ((d : ℝ) + 1) ^ 3 * (s - 1) ^ 2 / 36 * (1 * 2 * d)
              = (s - 1) ^ 2 * (d + 1) * d * (d * (d - 1) / 4 - (d + 1) ^ 2 / 18) := by ring
            have h3 : (0 : ℝ) ≤ (d : ℝ) * (d - 1) / 4 - (d + 1) ^ 2 / 18 := by nlinarith
            have : 0 ≤ (s - 1) ^ 2 * (d + 1) * d * (d * (d - 1) / 4 - (d + 1) ^ 2 / 18) := by
              positivity
            linarith
        _ ≤ d * (d - 1) * PP d s := by
            have : (0 : ℝ) ≤ d * (d - 1) := by nlinarith
            gcongr
  exact key (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- The ratio `SS` has the sign of `s - 1`. -/
lemma SS_mono (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : ((d : ℝ) - 1) * b < d) :
    SS d a ≤ SS d b := by
  have hd2 := two_le_cast hd
  have hder : ∀ s ∈ Set.Icc a b, HasDerivAt (SS d)
      ((d * (d - 1) * PP d s) / (s * (d - (d - 1) * s) * (d - 1 + s ^ d))) s := fun s hs =>
    SS_hasDerivAt hd (ha.trans_le hs.1) (by nlinarith [hs.2])
  have key : MonotoneOn (SS d) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs := interior_subset hs
    rw [(hder s hs).deriv]
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsb : ((d : ℝ) - 1) * s < d := by nlinarith [hs.2]
    have hsd : 0 < s ^ d := by positivity
    have h1 := PP_nonneg (d := d) hs0.le
    have h3 : (0 : ℝ) ≤ d * (d - 1) := by nlinarith
    exact div_nonneg (mul_nonneg h3 h1)
      (mul_nonneg (mul_nonneg hs0.le (by linarith)) (by linarith))
  exact key (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

lemma bet_eq (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs' : ((d : ℝ) - 1) * s < d) :
    bet d s = s * (1 - exp (-SS d s)) := by
  unfold bet; rw [← exp_neg_SS hd hs hs']; ring

lemma le_bet_of_le {s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (hs' : (d : ℝ) ≤ ((d : ℝ) - 1) * s) :
    s ≤ bet d s := by
  have hd2 := two_le_cast hd
  unfold bet
  have : 0 ≤ ((d - 1 + s ^ d) / d : ℝ) ^ d := by
    have : 0 < s ^ d := by positivity
    apply pow_nonneg; apply div_nonneg <;> linarith
  nlinarith

lemma bet_nonneg (hd : 2 ≤ d) {s : ℝ} (hs : 1 ≤ s) : 0 ≤ bet d s := by
  have hs0 : 0 < s := by linarith
  rcases lt_or_ge (((d : ℝ) - 1) * s) d with h | h
  · rw [bet_eq hd hs0 h]
    have h1 := SS_mono hd one_pos hs h
    rw [SS_one hd] at h1
    have : exp (-SS d s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg hs0.le (by linarith)
  · exact hs0.le.trans (le_bet_of_le hd hs0 h)

lemma bet_nonpos (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) : bet d s ≤ 0 := by
  have hd2 := two_le_cast hd
  have h : ((d : ℝ) - 1) * s < d := by nlinarith
  rw [bet_eq hd hs0 h]
  have h1 := SS_mono hd hs0 hs (by linarith)
  rw [SS_one hd] at h1
  have : 1 ≤ exp (-SS d s) := one_le_exp (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)

/-- Cubic lower bound for `bet` to the right of `1`. -/
lemma bet_lower (hd : 2 ≤ d) {s : ℝ} (hs : 1 ≤ s) (ht : s ^ (d + 1) ≤ 2) :
    ((d + 1) * (s - 1)) ^ 3 / 216 ≤ bet d s := by
  have hs0 : 0 < s := by linarith
  have hX : ((d : ℝ) + 1) * (s - 1) ≤ 1 := by
    have hb := one_add_mul_le_pow (a := s - 1) (by linarith) (d + 1)
    rw [show 1 + (s - 1) = s by ring] at hb
    push_cast at hb; linarith
  have hX0 : 0 ≤ ((d : ℝ) + 1) * (s - 1) := mul_nonneg (by positivity) (by linarith)
  have hX3 : (((d : ℝ) + 1) * (s - 1)) ^ 3 ≤ 1 := pow_le_one₀ hX0 hX
  have hX30 : 0 ≤ (((d : ℝ) + 1) * (s - 1)) ^ 3 := by positivity
  rcases lt_or_ge (((d : ℝ) - 1) * s) d with h | h
  · have h1 := SS_cubic hd one_pos hs (by norm_num) ht h
    rw [SS_one hd] at h1
    set X := (((d : ℝ) + 1) * (s - 1)) ^ 3 with hXdef
    have h2 : X / 108 ≤ SS d s := by simpa using h1
    rw [bet_eq hd hs0 h]
    have h3 : exp (-SS d s) ≤ exp (-(X / 108)) := exp_le_exp.mpr (by linarith)
    have h4 : exp (-(X / 108)) ≤ 1 / (1 + X / 108) := by
      rw [exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      have := add_one_le_exp (X / 108); linarith
    have h5 : 1 / (1 + X / 108) ≤ 1 - X / 216 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  · have := le_bet_of_le hd hs0 h
    linarith

/-- Cubic upper bound for `bet` to the left of `1`. -/
lemma bet_upper (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (ht : 1 / 2 ≤ s ^ (d + 1)) :
    bet d s ≤ -(((d + 1) * (1 - s)) ^ 3 / 216) := by
  have hd2 := two_le_cast hd
  have h : ((d : ℝ) - 1) * s < d := by nlinarith
  have hX30 : 0 ≤ (((d : ℝ) + 1) * (1 - s)) ^ 3 :=
    pow_nonneg (mul_nonneg (by positivity) (by linarith)) 3
  have h1 := SS_cubic hd hs0 hs ht (by norm_num) (by linarith)
  rw [SS_one hd] at h1
  have e : (((d : ℝ) + 1) * (s - 1)) ^ 3 = -(((d : ℝ) + 1) * (1 - s)) ^ 3 := by ring
  rw [e] at h1
  set X := (((d : ℝ) + 1) * (1 - s)) ^ 3 with hXdef
  have h2 : X / 108 ≤ -SS d s := by simp at h1; linarith
  have hs2 : 1 / 2 ≤ s := ht.trans (by
    calc s ^ (d + 1) ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs (by omega)
      _ = s := pow_one s)
  rw [bet_eq hd hs0 h]
  have h3 := add_one_le_exp (-SS d s)
  nlinarith

end CriticalMixing.HCLower
