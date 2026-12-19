import CriticalMixing.HardCore.Lower.CoefBound
import CriticalMixing.HardCore.Lower.Binom

/-!
# Bounds for the coefficients at the saddle point

`OneVarAt c` is the one-variable inequality (I1) of the blueprint with constant `c`.
The coefficient estimates accept any such constant. The theorem `oneVar` in
`Quartic.lean` supplies one at the final step.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- The one-variable inequality (I1), with the constant of its quartic deficit. -/
def OneVarAt (c : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 0 ≤ s →
    (1 + s ^ d / ((d : ℝ) - 1)) ^ (d + 1) + lam d ≤
      Lam d * (1 + s ^ (d + 1) / d) ^ d *
        exp (-(c / (d + 1) * min 1 ((s ^ (d + 1) - 1) ^ 4)))

/-- The quartic deficit at density `r / ((d+1) q)`. -/
def defi (c : ℝ) (d q r : ℕ) : ℝ := c / (d + 1) * min 1 (((r : ℝ) / q - 1) ^ 4)

/-- The main term in the bound of `coef d q r`. -/
def mainT (d q r : ℕ) : ℝ :=
  -((r : ℝ) / (d + 1)) * log (lam d) + (d : ℝ) / (d + 1) * ent r (((d + 1) * q : ℕ) - r)

variable {d : ℕ} {c : ℝ}

/-- The saddle point for `0 < r < (d+1) q`, with the properties used below. -/
lemma saddle (hd : 2 ≤ d) (hc : 0 ≤ c) (H : OneVarAt c) {q r : ℕ} (hr : 0 < r) (hrq : r < (d + 1) * q) :
    ∃ t z : ℝ, 0 < t ∧ 0 < z ∧
      t * (((d + 1) * q : ℕ) - r : ℝ) = d * r ∧
      (t ≤ 1 → t / (d - 1) ≤ z ∧ z ≤ 1 / (d - 1)) ∧
      (1 ≤ t → 1 / ((d : ℝ) - 1) ≤ z ∧ z ≤ t / (d - 1)) ∧
      ∀ A : ℝ, 0 ≤ A → coef d q r * z ^ r ≤ A * ((1 + z) ^ (d + 1) + lam d) ^ q →
        coef d q r ≤ A * (Lam d ^ q * exp (-(q * defi c d q r)) * exp (mainT d q r)) := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hrq
    · exact h
  have rq : (0 : ℝ) < q := by exact_mod_cast hq
  have rr : (0 : ℝ) < r := by exact_mod_cast hr
  set N : ℝ := (((d + 1) * q : ℕ) : ℝ) with hN
  have rN : N = (d + 1) * q := by rw [hN]; push_cast; ring
  have hNr : 0 < N - r := by
    rw [sub_pos, hN]; exact_mod_cast hrq
  have hN0 : 0 < N := by linarith
  set v : ℝ := r / (N - r) with hv
  have hv0 : 0 < v := by positivity
  set t : ℝ := d * v with ht
  have ht0 : 0 < t := by positivity
  set s : ℝ := t ^ (((d + 1 : ℕ) : ℝ)⁻¹) with hs
  have hs0 : 0 < s := rpow_pos_of_pos ht0 _
  have hst : s ^ (d + 1) = t := rpow_inv_natCast_pow ht0.le (by omega)
  set z : ℝ := s ^ d / (d - 1) with hz
  have hz0 : 0 < z := by positivity
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  refine ⟨t, z, ht0, hz0, ?_, ?_, ?_, ?_⟩
  · rw [ht, hv]; field_simp
  · intro h
    have hs1 : s ≤ 1 := by
      by_contra hcon
      have := one_lt_pow₀ (not_le.mp hcon) (by omega : d + 1 ≠ 0)
      rw [hst] at this; linarith
    rw [hz, ← hst]
    constructor
    · gcongr ?_ / _
      exact pow_le_pow_of_le_one hs0.le hs1 (by omega)
    · gcongr ?_ / _
      exact pow_le_one₀ hs0.le hs1
  · intro h
    have hs1 : 1 ≤ s := by
      by_contra hcon
      have := pow_lt_one₀ hs0.le (not_le.mp hcon) (by omega : d + 1 ≠ 0)
      rw [hst] at this; linarith
    rw [hz, ← hst]
    constructor
    · gcongr ?_ / _
      exact one_le_pow₀ hs1
    · gcongr ?_ / _
      exact pow_le_pow_right₀ hs1 (by omega)
  · intro A hA hcoef
    have hI := H d hd s hs0.le
    rw [← hz, hst] at hI
    have e1 : 1 + t / d = N / (N - r) := by
      have := hNr.ne'
      rw [ht, hv]; field_simp; ring
    rw [e1] at hI
    -- the deficit
    have hdef : defi c d q r ≤ c / (d + 1) * min 1 ((t - 1) ^ 4) := by
      unfold defi
      have e2 : (r : ℝ) / q - 1 = d / (d + t) * (t - 1) := by
        have h3 : t * (N - r) = d * r := by rw [ht, hv]; field_simp
        have h4 : (d : ℝ) + t ≠ 0 := by positivity
        have h5 : (r : ℝ) * (d + t) = t * N := by linear_combination -h3
        rw [rN] at h5
        field_simp
        linear_combination h5
      have e3 : ((r : ℝ) / q - 1) ^ 4 ≤ (t - 1) ^ 4 := by
        rw [e2, mul_pow]
        have h3 : (d : ℝ) / (d + t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h4 : ((d : ℝ) / (d + t)) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h3
        have h5 : 0 ≤ (t - 1) ^ 4 := by positivity
        nlinarith
      gcongr
    have hQ : (1 + z) ^ (d + 1) + lam d ≤ Lam d * (N / (N - r)) ^ d * exp (-defi c d q r) := by
      refine hI.trans ?_
      gcongr
    have hQ0 : 0 ≤ (1 + z) ^ (d + 1) + lam d := by positivity
    have hpow := pow_le_pow_left₀ hQ0 hQ q
    -- the logarithm of `z`
    have hzpow : z ^ (d + 1) = lam d * v ^ d := by
      have e4 : (s ^ d) ^ (d + 1) = t ^ d := by rw [← pow_mul, mul_comm, pow_mul, hst]
      rw [hz, div_pow, e4, ht, mul_pow]; unfold lam; ring
    have hlogz : log z = (log (lam d) + d * log v) / (d + 1) := by
      have h3 := congrArg log hzpow
      rw [log_pow, log_mul hlam.ne' (by positivity), log_pow] at h3
      push_cast at h3
      rw [eq_div_iff hD.ne']; linarith
    have hlogv : log v = log r - log (N - r) := by rw [hv, log_div rr.ne' hNr.ne']
    have hfin : (N / (N - r)) ^ (d * q) = exp (mainT d q r) * z ^ r := by
      have e5 : z ^ r = exp (r * log z) := by rw [← log_pow, exp_log (by positivity)]
      have e6 : (N / (N - r)) ^ (d * q) = exp (((d * q : ℕ) : ℝ) * (log N - log (N - r))) := by
        rw [← log_div hN0.ne' hNr.ne', ← log_pow, exp_log (by positivity)]
      rw [e5, e6, ← exp_add]
      congr 1
      unfold mainT ent ell
      rw [← hN, hlogz, hlogv]
      have e7 : (r : ℝ) + (N - r) = N := by ring
      rw [e7]
      push_cast
      have hq' : (q : ℝ) = N / (d + 1) := by rw [rN]; field_simp
      rw [hq']
      field_simp
      ring
    have hzr : 0 < z ^ r := by positivity
    refine le_of_mul_le_mul_right ?_ hzr
    calc coef d q r * z ^ r ≤ A * ((1 + z) ^ (d + 1) + lam d) ^ q := hcoef
      _ ≤ A * (Lam d * (N / (N - r)) ^ d * exp (-defi c d q r)) ^ q := by gcongr
      _ = A * (Lam d ^ q * (N / (N - r)) ^ (d * q) * exp (-(q * defi c d q r))) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← exp_natCast_mul]; congr 3; ring
      _ = _ := by rw [hfin]; ring

lemma ent_zero_left (b : ℝ) : ent 0 b = 0 := by simp [ent]

lemma ent_zero_right (a : ℝ) : ent a 0 = 0 := by simp [ent]

lemma defi_nonneg (hc : 0 ≤ c) (d q r : ℕ) : 0 ≤ defi c d q r := by
  unfold defi; positivity

/-- The endpoint `r = 0`. -/
lemma coef_zero (hd : 2 ≤ d) (H : OneVarAt c) {q : ℕ} :
    coef d q 0 ≤ Lam d ^ q * exp (-(q * defi c d q 0)) * exp (mainT d q 0) := by
  have hlam := lam_pos hd
  have hI := H d hd 0 le_rfl
  have e0 : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
  have e1 : (0 : ℝ) ^ (d + 1) = 0 := zero_pow (by omega)
  rw [e0, e1] at hI
  norm_num at hI
  have h1 := coef_le hd q 0 (z := 0) le_rfl
  rw [pow_zero, mul_one, add_zero, one_pow] at h1
  have e2 : mainT d q 0 = 0 := by unfold mainT; simp [ent_zero_left]
  have e3 : defi c d q 0 = c / (d + 1) := by unfold defi; norm_num
  rw [e2, exp_zero, mul_one, e3]
  calc coef d q 0 ≤ (1 + lam d) ^ q := h1
    _ ≤ (Lam d * exp (-(c / (d + 1)))) ^ q := by gcongr
    _ = _ := by rw [mul_pow, ← exp_natCast_mul]; congr 2; ring

/-- The activity is at most the growth rate. -/
lemma lam_le_Lam (hd : 2 ≤ d) : lam d ≤ Lam d := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  have key : ((d : ℝ) + 1) ^ d ≤ (d : ℝ) ^ d * (d + 1) := by
    have h3 : ((d : ℝ) + 1) ^ d = (d : ℝ) ^ d * (1 + 1 / d) ^ d := by
      rw [← mul_pow]; congr 1; field_simp
    have h4 : (1 + 1 / (d : ℝ)) ^ d ≤ 3 := by
      calc (1 + 1 / (d : ℝ)) ^ d ≤ (exp (1 / d)) ^ d := by
            gcongr; have := add_one_le_exp (1 / (d : ℝ)); linarith
        _ = exp 1 := by rw [← exp_natCast_mul]; congr 1; field_simp
        _ ≤ 3 := by have := exp_one_lt_d9; linarith
    rw [h3]
    have : (0 : ℝ) < (d : ℝ) ^ d := by positivity
    gcongr; linarith
  unfold lam Lam
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add (d : ℝ) d d]
  have h5 : (0 : ℝ) < (d : ℝ) ^ d := by positivity
  have h6 : (0 : ℝ) < ((d : ℝ) - 1) ^ (d + 1) := by positivity
  calc (d : ℝ) ^ d * (((d : ℝ) - 1) ^ (d + 1) * ((d : ℝ) + 1) ^ d)
      ≤ (d : ℝ) ^ d * (((d : ℝ) - 1) ^ (d + 1) * ((d : ℝ) ^ d * (d + 1))) := by gcongr
    _ = _ := by ring

/-- **The crude bound (C)**, for every `r`. -/
theorem coef_crude (hd : 2 ≤ d) (hc : 0 ≤ c) (H : OneVarAt c) {q r : ℕ} (hr : r ≤ (d + 1) * q) :
    coef d q r ≤ Lam d ^ q * exp (mainT d q r) := by
  have hLam := Lam_pos hd
  have hlam := lam_pos hd
  have drop : Lam d ^ q * exp (-(q * defi c d q r)) * exp (mainT d q r) ≤
      Lam d ^ q * exp (mainT d q r) := by
    have h1 : exp (-(q * defi c d q r)) ≤ 1 := by
      apply exp_le_one_iff.mpr
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (defi_nonneg hc d q r)
      linarith
    have h2 : 0 ≤ Lam d ^ q * exp (mainT d q r) := by positivity
    nlinarith
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact (coef_zero hd H).trans drop
  rcases hr.eq_or_lt with h | h
  · -- all half-edges are hit
    have e1 : coef d q r = 1 := by
      unfold coef
      rw [Finset.sum_eq_single 0]
      · simp [h]
      · intro t _ ht
        have hq : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | h'
          · simp at h; omega
          · exact h'
        have h1 : (d + 1) * (q - t) < r := by
          rw [h]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [Nat.choose_eq_zero_of_lt h1]; simp
      · intro h'; simp at h'
    have e2 : mainT d q r = -(q * log (lam d)) := by
      unfold mainT
      have : (((d + 1) * q : ℕ) : ℝ) - r = 0 := by rw [← h]; ring
      rw [this, ent_zero_right, h]; push_cast
      have hD : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have e3 : exp (-(q * log (lam d))) = (lam d ^ q)⁻¹ := by
      rw [exp_neg, ← log_pow, exp_log (by positivity)]
    rw [e1, e2, e3, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hlam.le (lam_le_Lam hd) q
  · obtain ⟨t, z, -, hz, -, -, -, K⟩ := saddle hd hc H hr0 h
    have h1 := K 1 zero_le_one (by rw [one_mul]; exact coef_le hd q r hz.le)
    rw [one_mul] at h1
    exact h1.trans drop

/-- The variance proxy at the saddle point. -/
lemma prox_lower (hd : 2 ≤ d) {t z u : ℝ} (hz : 0 < z) (hu0 : 0 ≤ u) (hu : u ≤ 3 / 2 * t)
    (ht3 : t ≤ 3 * d) (h1 : t ≤ 1 → t / (d - 1) ≤ z ∧ z ≤ 1 / (d - 1))
    (h2 : 1 ≤ t → 1 / ((d : ℝ) - 1) ≤ z ∧ z ≤ t / (d - 1)) :
    min u 1 / 6615 ≤ prox d z := by
  have hd2 := two_le_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam := lam_pos hd
  have hlam8 := lam_le hd
  set k := ((d : ℝ) + 1) * z / (1 + z) ^ 2 with hk
  have hk0 : 0 < k := by positivity
  have hk1 : min u 1 / 49 ≤ min k 1 := by
    refine le_min ?_ (by have := min_le_right u 1; linarith)
    rcases le_total t 1 with ht | ht
    · obtain ⟨a1, a2⟩ := h1 ht
      have a3 : z ≤ 1 := a2.trans (by rw [div_le_one hd1]; linarith)
      have a4 : t ≤ (d + 1) * z := by
        rw [div_le_iff₀ hd1] at a1; nlinarith
      have a5 : (1 + z) ^ 2 ≤ 4 := by nlinarith
      have a6 : ((d : ℝ) + 1) * z / 4 ≤ k := by rw [hk]; gcongr
      have := min_le_left u 1
      linarith
    · obtain ⟨a1, a2⟩ := h2 ht
      have a3 : z ≤ 6 := a2.trans (by rw [div_le_iff₀ hd1]; linarith)
      have a4 : 1 ≤ (d + 1) * z := by
        rw [div_le_iff₀ hd1] at a1; nlinarith
      have a5 : (1 + z) ^ 2 ≤ 49 := by nlinarith
      have a6 : ((d : ℝ) + 1) * z / 49 ≤ k := by rw [hk]; gcongr
      have := min_le_right u 1
      linarith
  have hP1 : 1 ≤ (1 + z) ^ (d + 1) := one_le_pow₀ (by linarith)
  have hP : (1 : ℝ) / 9 ≤ (1 + z) ^ (d + 1) / ((1 + z) ^ (d + 1) + lam d) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hpi : (1 : ℝ) / 5 ≤ 2 / π ^ 2 := by
    have h3 := pi_lt_d2
    have h4 := pi_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hkk : min k 1 / 3 ≤ k / (1 + 2 * k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rcases le_total k 1 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; linarith
  have hm0 : 0 ≤ min u 1 := le_min hu0 zero_le_one
  unfold prox
  rw [← hk]
  calc min u 1 / 6615 = 1 / 9 * (1 / 5 * ((min u 1 / 49) / 3)) := by ring
    _ ≤ 1 / 9 * (1 / 5 * (min k 1 / 3)) := by gcongr
    _ ≤ (1 + z) ^ (d + 1) / ((1 + z) ^ (d + 1) + lam d) * (2 / π ^ 2 * (k / (1 + 2 * k))) := by
        gcongr
    _ = _ := by ring

/-- **The sharp bound (C)**, when at most three quarters of the half-edges are hit. -/
theorem coef_sharp' (hd : 2 ≤ d) (hc : 0 ≤ c) (H : OneVarAt c) {q r : ℕ} (hq : 0 < q)
    (hr : 4 * r ≤ 3 * ((d + 1) * q)) :
    coef d q r ≤ 120 / √(1 + min (r : ℝ) q) *
      (Lam d ^ q * exp (-(q * defi c d q r)) * exp (mainT d q r)) := by
  have hLam := Lam_pos hd
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h1 := coef_zero hd H (q := q)
    have e : min ((0 : ℕ) : ℝ) (q : ℝ) = 0 := by simp
    rw [e, add_zero, Real.sqrt_one, div_one]
    have h2 : 0 ≤ Lam d ^ q * exp (-(q * defi c d q 0)) * exp (mainT d q 0) := by positivity
    linarith
  have hlt : r < (d + 1) * q := by
    have : 0 < (d + 1) * q := by positivity
    omega
  obtain ⟨t, z, ht, hz, htr, a1, a2, K⟩ := saddle hd hc H hr0 hlt
  refine K _ (by positivity) ?_
  have hd2 := two_le_cast hd
  have rq : (0 : ℝ) < q := by exact_mod_cast hq
  have rr : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have rq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : 4 * (r : ℝ) ≤ 3 * ((d + 1) * q) := by exact_mod_cast hr
  push_cast at htr
  have hNr : ((d : ℝ) + 1) * q / 4 ≤ (d + 1) * q - r := by linarith
  have ht3 : t ≤ 3 * d := by
    have h3 : 0 < ((d : ℝ) + 1) * q := by positivity
    have h4 : t * ((d + 1) * q / 4) ≤ t * ((d + 1) * q - r) := by gcongr
    rw [htr] at h4
    nlinarith
  have hu : (r : ℝ) / q ≤ 3 / 2 * t := by
    rw [div_le_iff₀ rq]
    have h4 : t * ((d + 1) * q - r) ≤ t * ((d + 1) * q) := by
      have : 0 ≤ t * r := by positivity
      nlinarith
    rw [htr] at h4
    have h5 : (d : ℝ) * r ≤ d * (3 / 2 * t * q) := by
      have : t * ((d + 1) * q) ≤ d * (3 / 2 * t * q) := by
        have h6 : 0 ≤ t * q := by positivity
        nlinarith
      linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have hp := prox_lower hd hz (by positivity) hu ht3 a1 a2
  set w := min (r : ℝ) q with hw
  have hw1 : 1 ≤ w := le_min rr rq1
  have hb : w / 6615 ≤ q * prox d z := by
    have h3 : (q : ℝ) * (min ((r : ℝ) / q) 1 / 6615) ≤ q * prox d z := by gcongr
    have h4 : (q : ℝ) * (min ((r : ℝ) / q) 1 / 6615) = w / 6615 := by
      rw [hw, ← mul_div_assoc, mul_min_of_nonneg _ _ rq.le]
      congr 2
      · field_simp
      · rw [mul_one]
    rwa [h4] at h3
  have h5 := coef_sharp hd q r hz (b := w / 6615) (by positivity) hb
  refine h5.trans ?_
  have h6 : 1 / √(w / 6615) ≤ 120 / √(1 + w) := by
    have h7 : √(1 + w) ≤ 120 * √(w / 6615) := by
      have e : (120 : ℝ) * √(w / 6615) = √(14400 * (w / 6615)) := by
        rw [Real.sqrt_mul (by norm_num), show (14400 : ℝ) = 120 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [e]; apply Real.sqrt_le_sqrt; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h7
  have hlam := lam_pos hd
  calc ((1 + z) ^ (d + 1) + lam d) ^ q / √(w / 6615)
      = 1 / √(w / 6615) * ((1 + z) ^ (d + 1) + lam d) ^ q := by ring
    _ ≤ _ := by gcongr

end CriticalMixing.HCLower
