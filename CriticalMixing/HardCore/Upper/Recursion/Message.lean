import CriticalMixing.HardCore.Upper.Recursion.Segment

/-!
# Contraction of messages

* `messageContraction : MessageContraction`, the mean square contraction (4.5) and the sup-norm
  contraction (4.6).
* `msg_par_root`: the mean square bound with `d + 1` slots, up to a constant.
* `msg_par_activity`: the message is Lipschitz in the logarithm of the local activity.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

section

variable {ι : Type} {d : ℕ} {s : Finset ι} {l : ℝ} {q q' : ι → ℝ}

/-- A bound for the squared gradient along the segment gives a mean square Lipschitz bound. -/
theorem msg_par_of_grad (hd : 2 ≤ d) (hl : 0 ≤ l) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d)
    (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) {C : ℝ}
    (hC : ∀ r : ι → ℝ, (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ qMax d) → par l s r * ∑ i ∈ s, r i ≤ C) :
    (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤
      C * ∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2 := by
  obtain ⟨r, F, h0, h1, hF⟩ := exists_segment d hl (qMax_lt_one hd) hq hq'
  set b : ι → ℝ := fun i => msg d (q i) - msg d (q' i)
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => √(C * ∑ i ∈ s, b i ^ 2) * t)
      √(C * ∑ i ∈ s, b i ^ 2) t := fun t _ => by
    simpa using (hasDerivAt_id t).const_mul √(C * ∑ i ∈ s, b i ^ 2)
  have key := abs_sub_le_of_deriv (fun t ht => (hF t ht).2) hg fun t ht => by
    have hr : ∀ i ∈ s, 0 ≤ r t i ∧ r t i ≤ qMax d := fun i hi => ((hF t ht).1 i hi).1
    have hp := par_nonneg hl fun i hi => (hr i hi).2.trans (qMax_lt_one hd).le
    refine Real.abs_le_sqrt ?_
    rw [neg_sq]
    calc _ ≤ (∑ i ∈ s, √(par l s (r t) * r t i) ^ 2) * ∑ i ∈ s, b i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (par l s (r t) * ∑ i ∈ s, r t i) * ∑ i ∈ s, b i ^ 2 := by
          rw [Finset.mul_sum s (r t)]
          congr 1
          exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg hp (hr i hi).1)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC _ hr) hB
  rw [h0, h1] at key
  by_cases hC0 : 0 ≤ C * ∑ i ∈ s, b i ^ 2
  · rw [← sq_abs]
    calc _ ≤ √(C * ∑ i ∈ s, b i ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = _ := Real.sq_sqrt hC0
  · exfalso
    have hp := par_nonneg hl fun i hi => (hq i hi).2.trans (qMax_lt_one hd).le
    exact hC0 (mul_nonneg ((mul_nonneg hp (Finset.sum_nonneg fun i hi => (hq i hi).1)).trans
      (hC q hq)) hB)

/-- The mean square contraction. -/
theorem msg_par_sq (hd : 2 ≤ d) (hs : s.card ≤ d) (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) :
    (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤
      (∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2) / d := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have := msg_par_of_grad hd hl hq hq' (C := 1 / d) fun r hr => by
    rw [le_div_iff₀ hd0]
    linarith [deficit_nonneg hd hs hl hl' hr]
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The mean square bound at the top, where there may be `d + 1` slots. -/
theorem msg_par_root (hd : 2 ≤ d) (hs : s.card ≤ d + 1) (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) :
    (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤
      648 * ((∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2) / d) := by
  have hd2 := two_le_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have := msg_par_of_grad hd hl hq hq' (C := 648 / d) fun r hr => by
    have h1 := mul_par_le hd hl hl' hr
    have h0 := par_nonneg hl fun i hi => (hr i hi).2.trans (qMax_lt_one hd).le
    have h2 : ∑ i ∈ s, r i ≤ 54 := by
      calc ∑ i ∈ s, r i ≤ ∑ _i ∈ s, qMax d := Finset.sum_le_sum fun i hi => (hr i hi).2
        _ = s.card * qMax d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d + 1) * qMax d :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (qMax_nonneg hd)
        _ ≤ 54 := by nlinarith [mul_qMax_le hd, qMax_nonneg hd]
    have h3 : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i hi => (hr i hi).1
    rw [le_div_iff₀ hd0]
    calc _ = (d * par l s r) * ∑ i ∈ s, r i := by ring
      _ ≤ 12 * 54 := mul_le_mul h1 h2 h3 (by norm_num)
      _ = 648 := by norm_num
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The sup-norm bound at the top. -/
theorem msg_par_root_sup (hd : 2 ≤ d) (hs : s.card ≤ d + 1) (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) {M : ℝ}
    (hM : ∀ i ∈ s, |msg d (q i) - msg d (q' i)| ≤ M) (hM0 : 0 ≤ M) :
    |msg d (par l s q) - msg d (par l s q')| ≤ 32 * M := by
  have hd2 := two_le_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 := msg_par_root hd hs hl hl' hq hq'
  have h2 : ∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2 ≤ (d + 1) * M ^ 2 := by
    calc _ ≤ ∑ _i ∈ s, M ^ 2 := Finset.sum_le_sum fun i hi => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i hi) 2
      _ = s.card * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg M)
  have h3 : (∑ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2) / d ≤ 3 / 2 * M ^ 2 := by
    rw [div_le_iff₀ hd0]
    nlinarith [sq_nonneg M]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg M]

/-- Lipschitz dependence on the logarithm of the activity, with derivative `x / 2`. -/
theorem msg_par_activity (hd : 2 ≤ d) {l' : ℝ} (hl : 0 < l) (hle : l ≤ Real.exp 1 * lamC d)
    (hl' : 0 < l') (hle' : l' ≤ Real.exp 1 * lamC d) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) :
    |msg d (par l s q) - msg d (par l' s q)| ≤ 3 * |Real.log l - Real.log l'| := by
  have hm := qMax_lt_one hd
  set P := ∏ i ∈ s, (1 - q i) with hP
  have hP0 : 0 ≤ P := vac_nonneg fun i hi => (hq i hi).2.trans hm.le
  set F : ℝ → ℝ := fun τ => √(d : ℝ) * Real.arsinh (√P * Real.exp (τ / 2)) with hF
  have hz : ∀ τ, (√P * Real.exp (τ / 2)) ^ 2 = Real.exp τ * P := fun τ => by
    rw [mul_pow, Real.sq_sqrt hP0, ← Real.exp_natCast_mul]
    ring_nf
  have hval : ∀ x : ℝ, 0 < x → msg d (par x s q) = F (Real.log x) := fun x hx => by
    simp only [hF]
    rw [← artanh_sqrt_odds (mul_nonneg (Real.sqrt_nonneg P) (Real.exp_pos _).le), hz,
      Real.exp_log hx]
    rfl
  have hder : ∀ τ, HasDerivAt F (√(d : ℝ) *
      (Real.tanh (Real.arsinh (√P * Real.exp (τ / 2))) / 2)) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => √P * Real.exp (τ / 2))
        (√P * (Real.exp (τ / 2) * (1 / 2))) τ :=
      (((hasDerivAt_id τ).div_const 2).exp).const_mul √P
    refine (h1.arsinh.const_mul √(d : ℝ)).congr_deriv ?_
    rw [tanh_arsinh', smul_eq_mul]
    ring
  have hbound : ∀ τ ∈ Set.Iic (Real.log (Real.exp 1 * lamC d)),
      ‖√(d : ℝ) * (Real.tanh (Real.arsinh (√P * Real.exp (τ / 2))) / 2)‖ ≤ 3 := fun τ hτ => by
    have hz0 : 0 ≤ √P * Real.exp (τ / 2) := mul_nonneg (Real.sqrt_nonneg P) (Real.exp_pos _).le
    have h1 : Real.tanh (Real.arsinh (√P * Real.exp (τ / 2))) = √(par (Real.exp τ) s q) := by
      rw [tanh_arsinh', par, ← hP, ← hz, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hz0]
    have h2 : Real.exp τ ≤ Real.exp 1 * lamC d := by
      rw [← Real.exp_log (exp_lamC_pos hd)]; exact Real.exp_le_exp.2 hτ
    have h3 : par (Real.exp τ) s q ≤ qMax d := par_le_qMax (Real.exp_pos τ).le h2
      fun i hi => ⟨(hq i hi).1, (hq i hi).2.trans hm.le⟩
    have h4 : √(d : ℝ) * √(par (Real.exp τ) s q) ≤ 6 := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_le_left (by norm_num)]
      linarith [mul_le_of_le_qMax hd h3]
    rw [h1, Real.norm_of_nonneg (by positivity)]
    linarith
  have := (convex_Iic (Real.log (Real.exp 1 * lamC d))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ _ => (hder τ).hasDerivWithinAt) hbound (Real.log_le_log hl' hle') (Real.log_le_log hl hle)
  rw [hval l hl, hval l' hl']
  exact this

end

/-- The bounds (4.5) and (4.6). -/
theorem _root_.CriticalMixing.HardCoreUpper.messageContraction : MessageContraction := by
  obtain ⟨c, hc, H⟩ := squaredContraction
  set c' := min c (1 / 1000) with hc'
  have hc0 : 0 < c' := lt_min hc (by norm_num)
  have hc1 : c' ≤ c := min_le_left _ _
  have hc2 : c' ≤ 1 / 1000 := min_le_right _ _
  refine ⟨c' / 48, by positivity, ?_⟩
  intro d hd ι s hs l q q' hl hl' hq hq'
  refine ⟨msg_par_sq hd hs hl hl' hq hq', fun M hM hM0 => ?_⟩
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hm := qMax_lt_one hd
  have hsq := msg_par_sq hd hs hl hl' hq hq'
  have hpar : ∀ r : ι → ℝ, (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ qMax d) →
      0 ≤ par l s r ∧ par l s r ≤ qMax d := fun r hr =>
    ⟨par_nonneg hl fun i hi => (hr i hi).2.trans hm.le,
      par_le_qMax hl (hl'.trans (lamC_le_exp hd)) fun i hi => ⟨(hr i hi).1, (hr i hi).2.trans hm.le⟩⟩
  have hU := abs_msg_sub_le hd (hpar q hq) (hpar q' hq')
  set b : ι → ℝ := fun i => msg d (q i) - msg d (q' i) with hb
  set D := ∑ i ∈ s, b i ^ 2 with hD
  have hD1 : D ≤ d * 11664 := by
    calc D ≤ ∑ _i ∈ s, (11664 : ℝ) := Finset.sum_le_sum fun i hi => by
          have := abs_msg_sub_le hd (hq i hi) (hq' i hi)
          rw [← sq_abs]
          calc |b i| ^ 2 ≤ 108 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            _ = 11664 := by norm_num
      _ = s.card * 11664 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by norm_num)
  by_cases hcase : D / d ≤ M ^ 2 / 4
  · have h1 : (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤ 11664 := by
      rw [← sq_abs]
      calc _ ≤ (108 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hU 2
        _ = 11664 := by norm_num
    have h2 : c' / 48 * M ^ 2 ≤ 1 / 48000 * M ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
    have h3 : 0 ≤ c' / 48 * M ^ 2 := by positivity
    have h4 := mul_le_mul h1 h2 h3 (by norm_num)
    nlinarith [sq_nonneg M]
  push Not at hcase
  set e : ι → ℝ := fun i => msg d (q' i) - msg d (1 / d)
  obtain ⟨r, F, h0, h1, hF⟩ := exists_segment d hl hm hq hq'
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t => M * (t - c / d * ∑ i ∈ s, (e i ^ 2 * t + e i * b i * t ^ 2 + b i ^ 2 * t ^ 3 / 3)))
      (M * (1 - c / d * ∑ i ∈ s, (e i + t * b i) ^ 2)) t := fun t _ => by
    have h2 : ∀ i ∈ s, HasDerivAt
        (fun t => e i ^ 2 * t + e i * b i * t ^ 2 + b i ^ 2 * t ^ 3 / 3) ((e i + t * b i) ^ 2) t :=
      fun i _ => by
        have a1 := (hasDerivAt_id t).const_mul (e i ^ 2)
        have a2 := (hasDerivAt_pow 2 t).const_mul (e i * b i)
        have a3 := ((hasDerivAt_pow 3 t).const_mul (b i ^ 2)).div_const 3
        refine ((a1.add a2).add a3).congr_deriv ?_
        simp only [Nat.cast_ofNat]
        ring
    exact ((hasDerivAt_id t).sub ((HasDerivAt.fun_sum h2).const_mul (c / d))).const_mul M
  have key := abs_sub_le_of_deriv (fun t ht => (hF t ht).2) hg fun t ht => by
    have hr : ∀ i ∈ s, 0 ≤ r t i ∧ r t i ≤ qMax d := fun i hi => ((hF t ht).1 i hi).1
    have h3 := (H d hd ι s hs l (r t) hl hl' hr).2.2
    have hcard : (0 : ℝ) ≤ d - s.card := sub_nonneg.2 (by exact_mod_cast hs)
    have e1 : ∑ i ∈ s, (msg d (r t i) - msg d (1 / d)) ^ 2 = ∑ i ∈ s, (e i + t * b i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [((hF t ht).1 i hi).2]; ring
    rw [e1, mul_add] at h3
    have h4 : 0 ≤ c / d * (d - s.card) := by positivity
    rw [abs_neg]
    calc _ ≤ ∑ i ∈ s, |√(par l s (r t) * r t i) * b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, √(par l s (r t) * r t i) * M := Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hM i hi) (Real.sqrt_nonneg _)
      _ = M * ∑ i ∈ s, √(par l s (r t) * r t i) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hM0
  rw [h0, h1] at key
  have hsum : D / 12 ≤ ∑ i ∈ s, (e i ^ 2 * 1 + e i * b i * 1 ^ 2 + b i ^ 2 * 1 ^ 3 / 3) := by
    rw [hD, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (e i + b i / 2)]
  have hzero : ∑ i ∈ s, (e i ^ 2 * 0 + e i * b i * 0 ^ 2 + b i ^ 2 * 0 ^ 3 / 3) = 0 :=
    Finset.sum_eq_zero fun i _ => by ring
  rw [hzero] at key
  set z := c' / 48 * M ^ 2 with hz
  have hz0 : 0 ≤ z := by positivity
  have hM2 : M ^ 2 < 46656 := by
    have : D / d ≤ 11664 := by rw [div_le_iff₀ hd0]; linarith
    linarith
  have hz1 : z ≤ 1 := by
    have : c' / 48 * M ^ 2 ≤ 1 / 48000 * 46656 :=
      mul_le_mul (by linarith) hM2.le (sq_nonneg M) (by norm_num)
    linarith
  have hzD : z ≤ c / d * (D / 12) := by
    have h3 : c / d * (D / 12) = c / 12 * (D / d) := by ring
    rw [h3, hz]
    have h4 : c / 12 * (M ^ 2 / 4) ≤ c / 12 * (D / d) :=
      mul_le_mul_of_nonneg_left hcase.le (by positivity)
    have h5 : c' / 48 * M ^ 2 ≤ c / 48 * M ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M)
    linarith
  have hfin : |msg d (par l s q) - msg d (par l s q')| ≤ M * (1 - z) := by
    refine key.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ c / d)
    have h4 : z ≤ c / d * ∑ i ∈ s, (e i ^ 2 * 1 + e i * b i * 1 ^ 2 + b i ^ 2 * 1 ^ 3 / 3) :=
      hzD.trans h3
    have := mul_le_mul_of_nonneg_left h4 hM0
    nlinarith
  have hsq' : (msg d (par l s q) - msg d (par l s q')) ^ 2 ≤ (M * (1 - z)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hfin 2
  calc _ ≤ (M * (1 - z)) ^ 2 * (1 + z) := mul_le_mul_of_nonneg_right hsq' (by linarith)
    _ = M ^ 2 * ((1 - z) ^ 2 * (1 + z)) := by ring
    _ ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) (sq_nonneg M)
    _ = M ^ 2 := mul_one _

end CriticalMixing.HardCoreUpper.Recursion
