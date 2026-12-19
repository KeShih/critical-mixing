import CriticalMixing.HardCore.Lower.OneVar
import CriticalMixing.HardCore.Lower.CoefUpper

/-!
# A uniform quartic bound for the critical generating function

Write x = s^(d+1). The logarithm of the comparison term divided by the generating
function vanishes at 1. Its derivative factors as a nonnegative multiple of
`bet d s`. On 1/2 ≤ x ≤ 2 the multiplier is bounded below uniformly in d, so the
cubic bounds for `bet` integrate to a quartic estimate. Monotonicity handles both tails.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

namespace Quartic

variable {d : ℕ} {s : ℝ}

def u (d : ℕ) (s : ℝ) : ℝ := ((d : ℝ) - 1 + s ^ d) / d

/-- The normalized logarithmic gap. -/
def gap (d : ℕ) (s : ℝ) : ℝ :=
  log (d + 1) + d * (log (d + s ^ (d + 1)) - log (d + 1)) -
    log (1 + d * u d s ^ (d + 1))

def factor (d : ℕ) (s : ℝ) : ℝ :=
  (d + 1) * d * s ^ (d - 1) / ((d + s ^ (d + 1)) * (1 + d * u d s ^ (d + 1)))

lemma u_pos (hd : 2 ≤ d) (hs : 0 ≤ s) : 0 < u d s := by
  have hd2 := two_le_cast hd
  unfold u
  exact div_pos (by linarith [pow_nonneg hs d]) (by linarith)

lemma gap_one (hd : 2 ≤ d) : gap d 1 = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by linarith [two_le_cast hd]
  have hu : u d 1 = 1 := by simp [u, hd0]
  simp [gap, hu, add_comm]

lemma factor_nonneg (hd : 2 ≤ d) (hs : 0 ≤ s) : 0 ≤ factor d s := by
  have hu := u_pos hd hs
  unfold factor
  positivity

lemma gap_hasDerivAt (hd : 2 ≤ d) (hs : 0 ≤ s) :
    HasDerivAt (gap d) (factor d s * bet d s) s := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hu := u_pos hd hs
  have hA : 0 < (d : ℝ) + s ^ (d + 1) := by positivity
  have hB : 0 < 1 + (d : ℝ) * u d s ^ (d + 1) := by positivity
  have h1 : HasDerivAt (u d) (s ^ (d - 1)) s := by
    refine (((hasDerivAt_pow d s).const_add ((d : ℝ) - 1)).div_const (d : ℝ)).congr_deriv ?_
    field_simp
  have h2 : HasDerivAt (fun t => (d : ℝ) + t ^ (d + 1)) (((d : ℝ) + 1) * s ^ d) s := by
    simpa using (hasDerivAt_pow (d + 1) s).const_add (d : ℝ)
  have h3 : HasDerivAt (fun t => 1 + (d : ℝ) * u d t ^ (d + 1))
      (d * ((d + 1) * u d s ^ d * s ^ (d - 1))) s := by
    simpa using ((h1.pow (d + 1)).const_mul (d : ℝ)).const_add 1
  refine (((((h2.log hA.ne').sub_const (log (d + 1))).const_mul (d : ℝ)).const_add
    (log (d + 1))).sub (h3.log hB.ne')).congr_deriv ?_
  have hd1 : (d : ℝ) * u d s = d - 1 + s ^ d := by unfold u; field_simp
  have hpow : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hbet : s * (1 + (d : ℝ) * u d s ^ (d + 1)) - u d s ^ d * (d + s ^ (d + 1)) =
      bet d s := by
    change _ = s - u d s ^ d * (d - (d - 1) * s)
    rw [pow_succ (u d s), pow_succ s, mul_left_comm (d : ℝ) (u d s ^ d), hd1]
    ring
  unfold factor
  rw [← hbet]
  field_simp
  rw [hpow]
  ring

/-- The derivative retains a constant fraction of the cubic on the central interval. -/
lemma factor_lower (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hl : 1 / 2 ≤ s ^ (d + 1)) (hr : s ^ (d + 1) ≤ 2) : 1 / 32 ≤ factor d s := by
  have hd2 := two_le_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hu := u_pos hd hs
  have hs1 : 1 / 2 ≤ s ^ (d - 1) := by
    rcases le_total 1 s with h | h
    · exact le_trans (by norm_num) (one_le_pow₀ h)
    · exact hl.trans (pow_le_pow_of_le_one hs h (by omega))
  have hs2 : s ^ d ≤ 2 := by
    rcases le_total 1 s with h | h
    · exact (pow_le_pow_right₀ h (by omega : d ≤ d + 1)).trans hr
    · exact (pow_le_one₀ hs h).trans (by norm_num)
  have hu1 : u d s ≤ 1 + 1 / d := by
    unfold u
    rw [div_le_iff₀ hd0, add_mul, div_mul_cancel₀ _ hd0.ne']
    linarith
  have hu2 : u d s ≤ 2 := by
    refine hu1.trans ?_
    have h : 1 / (d : ℝ) ≤ 1 := by rw [div_le_iff₀ hd0]; linarith
    linarith
  have hu3 : u d s ^ d ≤ 3 := by
    have he : u d s ≤ exp (1 / d) := hu1.trans (by linarith [add_one_le_exp (1 / (d : ℝ))])
    refine (pow_le_pow_left₀ hu.le he d).trans ?_
    rw [← exp_natCast_mul, mul_one_div_cancel hd0.ne']
    linarith [exp_one_lt_d9]
  have hu4 : u d s ^ (d + 1) ≤ 6 := by
    rw [pow_succ]
    exact (mul_le_mul hu3 hu2 hu.le (by norm_num)).trans (by norm_num)
  unfold factor
  rw [le_div_iff₀ (by positivity)]
  have hD : (d + s ^ (d + 1)) * (1 + d * u d s ^ (d + 1)) ≤ 2 * d * (7 * d) := by
    apply mul_le_mul (by linarith) (by nlinarith) <;> positivity
  have hN := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ (d + 1) * d by positivity)
  nlinarith

/-- Compare two values using only the sign in the open interval, including when
the left endpoint is zero. -/
private lemma difference {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hder : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hsign : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hder x (interior_subset hx)).deriv]
    exact hsign x (by rwa [interior_Icc] at hx)
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma difference_rev {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hder : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hsign : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have h := difference (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hder x hx).neg) (fun x hx => neg_nonneg.mpr (hsign x hx))
  exact neg_le_neg_iff.mp h

lemma gap_right (hd : 2 ≤ d) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    gap d a ≤ gap d b := by
  refine difference (f' := fun t => factor d t * bet d t) hab
    (fun t ht => gap_hasDerivAt hd (by linarith [ht.1])) ?_
  intro t ht
  exact mul_nonneg (factor_nonneg hd (by linarith [ht.1])) (bet_nonneg hd (ha.trans ht.1.le))

lemma gap_left (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gap d b ≤ gap d a := by
  refine difference_rev (f' := fun t => factor d t * bet d t) hab
    (fun t ht => gap_hasDerivAt hd (ha.trans ht.1)) ?_
  intro t ht
  exact mul_nonpos_of_nonneg_of_nonpos (factor_nonneg hd (ha.trans ht.1.le))
    (bet_nonpos hd (lt_of_le_of_lt ha ht.1) (ht.2.le.trans hb))

/-- Subtract the antiderivative of the cubic comparison. -/
def rem (d : ℕ) (s : ℝ) : ℝ :=
  gap d s - ((d + 1) * (s - 1)) ^ 4 / (27648 * (d + 1))

def remSlope (d : ℕ) (s : ℝ) : ℝ :=
  factor d s * bet d s - ((d + 1) * (s - 1)) ^ 3 / 6912

lemma rem_deriv (hd : 2 ≤ d) (hs : 0 ≤ s) : HasDerivAt (rem d) (remSlope d s) s := by
  have hx : HasDerivAt (fun x : ℝ => ((d : ℝ) + 1) * (x - 1)) ((d : ℝ) + 1) s := by
    simpa using ((hasDerivAt_id s).sub_const 1).const_mul ((d : ℝ) + 1)
  refine ((gap_hasDerivAt hd hs).sub
    ((hx.pow 4).div_const (27648 * ((d : ℝ) + 1)))).congr_deriv ?_
  unfold remSlope
  norm_num
  field_simp
  ring

lemma rem_nonneg (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hl : 1 / 2 ≤ s ^ (d + 1)) (hr : s ^ (d + 1) ≤ 2) : 0 ≤ rem d s := by
  have hzero : rem d 1 = 0 := by simp [rem, gap_one hd]
  rw [← hzero]
  rcases le_total 1 s with h | h
  · refine difference (f' := remSlope d) h (fun t ht => rem_deriv hd (by linarith [ht.1])) ?_
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht1 : 1 / 2 ≤ t ^ (d + 1) := (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (one_le_pow₀ ht.1.le)
    have ht2 := (pow_le_pow_left₀ ht0 ht.2.le (d + 1)).trans hr
    have hm := mul_le_mul_of_nonneg_right (factor_lower hd ht0 ht1 ht2) (bet_nonneg hd ht.1.le)
    unfold remSlope
    linarith only [hm, bet_lower hd ht.1.le ht2]
  · refine difference_rev (f' := remSlope d) h (fun t ht => rem_deriv hd (hs.trans ht.1)) ?_
    intro t ht
    have ht0 := lt_of_le_of_lt hs ht.1
    have ht1 := hl.trans (pow_le_pow_left₀ hs ht.1.le (d + 1))
    have ht2 : t ^ (d + 1) ≤ 2 := (pow_le_one₀ ht0.le ht.2.le).trans (by norm_num)
    have hm := mul_le_mul_of_nonpos_right (factor_lower hd ht0.le ht1 ht2)
      (bet_nonpos hd ht0 ht.2.le)
    have he : (((d : ℝ) + 1) * (t - 1)) ^ 3 = -(((d : ℝ) + 1) * (1 - t)) ^ 3 := by ring
    unfold remSlope
    rw [he]
    linarith only [hm, bet_upper hd ht0 ht.2.le ht1]

/-- Convert the scaled distance from 1 into a distance in the saddle variable. -/
lemma pow_dist (hs : 0 ≤ s) (hr : s ^ (d + 1) ≤ 2) :
    (s ^ (d + 1) - 1) ^ 4 ≤ 16 * (((d : ℝ) + 1) * (s - 1)) ^ 4 := by
  have hab : |s ^ (d + 1) - 1| ≤ 2 * |((d : ℝ) + 1) * (s - 1)| := by
    rcases le_total 1 s with h | h
    · have hs0 : 0 < s := by linarith
      have h1 : 0 < 1 / s := by positivity
      have hh := one_add_mul_le_pow (a := 1 / s - 1) (by linarith) (d + 1)
      rw [show 1 + (1 / s - 1) = 1 / s by ring, one_div_pow, le_div_iff₀ (by positivity)] at hh
      push_cast at hh
      have hx : (1 / s - 1) * s ^ (d + 1) = -(s - 1) * s ^ d := by
        rw [pow_succ]; field_simp; ring
      rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h)),
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h))]
      have hu := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h (by omega : d ≤ d + 1)).trans hr)
        (show 0 ≤ ((d : ℝ) + 1) * (s - 1) from mul_nonneg (by positivity) (sub_nonneg.mpr h))
      linarith only [hh, hu, congrArg (fun x : ℝ => ((d : ℝ) + 1) * x) hx]
    · have hh := one_add_mul_le_pow (a := s - 1) (by linarith) (d + 1)
      rw [show 1 + (s - 1) = s by ring] at hh
      push_cast at hh
      have hx : ((d : ℝ) + 1) * (s - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
      rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hs h)), abs_of_nonpos hx]
      linarith only [hh, hx]
  have hp := pow_le_pow_left₀ (abs_nonneg _) hab 4
  rw [mul_pow, (by decide : Even 4).pow_abs, (by decide : Even 4).pow_abs] at hp
  norm_num at hp
  exact hp

lemma central (hd : 2 ≤ d) (hs : 0 ≤ s) (hl : 1 / 2 ≤ s ^ (d + 1))
    (hr : s ^ (d + 1) ≤ 2) :
    (s ^ (d + 1) - 1) ^ 4 / (442368 * (d + 1)) ≤ gap d s := by
  have hh := rem_nonneg hd hs hl hr
  unfold rem at hh
  apply le_trans _ (sub_nonneg.mp hh)
  field_simp
  linarith only [pow_dist hs hr]

/-- Clip the saddle variable to [1/2, 2]. The smaller of the two endpoint
distances from 1 is 1/2, so this loses at most a factor of 16. -/
lemma global_gap (hd : 2 ≤ d) (hs : 0 ≤ s) :
    (1 / 7077888) / (d + 1) * min 1 ((s ^ (d + 1) - 1) ^ 4) ≤ gap d s := by
  have reduce : ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ t ^ (d + 1) → t ^ (d + 1) ≤ 2 →
      gap d t ≤ gap d s →
      min 1 ((s ^ (d + 1) - 1) ^ 4) ≤ 16 * (t ^ (d + 1) - 1) ^ 4 →
      (1 / 7077888) / (d + 1) * min 1 ((s ^ (d + 1) - 1) ^ 4) ≤ gap d s := by
    intro t ht hl hr hg he
    refine le_trans ?_ ((central hd ht hl hr).trans hg)
    field_simp
    linarith only [he]
  have hc : Continuous (fun t : ℝ => t ^ (d + 1)) := continuous_id.pow _
  rcases lt_or_ge (s ^ (d + 1)) (1 / 2) with h | h
  · have hs1 : s ≤ 1 := by
      by_contra! hh
      linarith [one_le_pow₀ (n := d + 1) hh.le]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs1 hc.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc (s ^ (d + 1)) (1 ^ (d + 1)) from ⟨h.le, by norm_num⟩)
    change t ^ (d + 1) = 1 / 2 at he
    refine reduce t (hs.trans ht.1) he.ge (by rw [he]; norm_num) (gap_left hd hs ht.1 ht.2) ?_
    apply le_trans (min_le_left _ _)
    rw [he]; norm_num
  rcases le_or_gt (s ^ (d + 1)) 2 with h' | h'
  · refine reduce s hs h h' le_rfl ?_
    exact (min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · have hs1 : 1 ≤ s := by
      by_contra! hh
      linarith [pow_le_one₀ (n := d + 1) hs hh.le]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hs1 hc.continuousOn
      (show (2 : ℝ) ∈ Set.Icc (1 ^ (d + 1)) (s ^ (d + 1)) from ⟨by norm_num, h'.le⟩)
    change t ^ (d + 1) = 2 at he
    refine reduce t (le_trans zero_le_one ht.1) (by rw [he]; norm_num) he.le
      (gap_right hd ht.1 ht.2) ?_
    apply le_trans (min_le_left _ _)
    rw [he]; norm_num

lemma numerator (hd : 2 ≤ d) (s : ℝ) :
    (1 + s ^ d / ((d : ℝ) - 1)) ^ (d + 1) + lam d =
      lam d * (1 + d * u d s ^ (d + 1)) := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hm : (0 : ℝ) < (d : ℝ) - 1 := by linarith [two_le_cast hd]
  have e : 1 + s ^ d / ((d : ℝ) - 1) = ((d : ℝ) - 1 + s ^ d) / (d - 1) := by
    field_simp
  rw [e, div_pow]
  unfold lam u
  rw [div_pow, pow_succ (d : ℝ) d]
  field_simp
  ring

lemma denominator (hd : 2 ≤ d) (s : ℝ) :
    Lam d * (1 + s ^ (d + 1) / d) ^ d =
      lam d * ((d + 1) * (((d : ℝ) + s ^ (d + 1)) / (d + 1)) ^ d) := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hm : (0 : ℝ) < (d : ℝ) - 1 := by linarith [two_le_cast hd]
  have e : 1 + s ^ (d + 1) / d = ((d : ℝ) + s ^ (d + 1)) / d := by field_simp
  rw [e, div_pow, div_pow]
  unfold Lam lam
  rw [two_mul, pow_add]
  field_simp

lemma compare (hd : 2 ≤ d) (hs : 0 ≤ s) {z : ℝ} (hz : z ≤ gap d s) :
    (1 + s ^ d / ((d : ℝ) - 1)) ^ (d + 1) + lam d ≤
      Lam d * (1 + s ^ (d + 1) / d) ^ d * exp (-z) := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hu := u_pos hd hs
  have hA : 0 < (d : ℝ) + s ^ (d + 1) := by positivity
  have hB : 0 < 1 + (d : ℝ) * u d s ^ (d + 1) := by positivity
  have hh : log (1 + (d : ℝ) * u d s ^ (d + 1)) ≤
      log (d + 1) + d * (log (d + s ^ (d + 1)) - log (d + 1)) + -z := by
    unfold gap at hz; linarith only [hz]
  rw [log_le_iff_le_exp hB, exp_add, exp_add, exp_natCast_mul, exp_sub, exp_log hA,
    exp_log (by positivity : (0 : ℝ) < d + 1)] at hh
  rw [numerator hd, denominator hd, mul_assoc (lam d)]
  exact mul_le_mul_of_nonneg_left hh (lam_pos hd).le

end Quartic

/-- The critical saddle inequality with an absolute constant, for all degrees. -/
theorem oneVar : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ OneVarAt c := by
  refine ⟨1 / 7077888, by norm_num, by norm_num, ?_⟩
  intro d hd s hs
  exact Quartic.compare hd hs (Quartic.global_gap hd hs)

end CriticalMixing.HCLower
