import CriticalMixing.HardCore.Upper.Setup
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar facts for the marginal recursion

Numerical bounds for `lamC` and `qMax`, the range of `par`, and Lipschitz bounds between a probability
and its message. The constants are not optimized.
-/

noncomputable section

open Finset

namespace CriticalMixing.HardCoreUpper.Recursion

/-! ## The critical activity -/

theorem two_le_cast {d : ℕ} (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

theorem lamC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < lamC d := by
  have h1 := two_le_cast hd
  exact div_pos (by positivity) (pow_pos (by linarith) _)

theorem exp_one_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem one_lt_exp_one : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem mul_lamC_le {d : ℕ} (hd : 2 ≤ d) : d * lamC d ≤ 12 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have key : ((m + 1 : ℕ) : ℝ) * lamC (m + 1) = (1 + 1 / (m : ℝ)) ^ m * (1 + 1 / (m : ℝ)) ^ 2 := by
    unfold lamC
    push_cast
    rw [show (m : ℝ) + 1 - 1 = m by ring, one_add_div hm0.ne', div_pow, div_pow]
    field_simp
    ring
  rw [key]
  have he : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / m)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have h2 : (1 + 1 / (m : ℝ)) ^ 2 ≤ 4 := by
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm
    have h0 : 0 ≤ 1 / (m : ℝ) := by positivity
    nlinarith
  have := exp_one_lt
  calc _ ≤ Real.exp 1 * 4 := mul_le_mul he h2 (by positivity) (Real.exp_pos 1).le
    _ ≤ 12 := by linarith

theorem lamC_le {d : ℕ} (hd : 2 ≤ d) : lamC d ≤ 6 := by
  have := mul_lamC_le hd
  have h2 := two_le_cast hd
  nlinarith [lamC_pos hd]

theorem lamC_le_exp {d : ℕ} (hd : 2 ≤ d) : lamC d ≤ Real.exp 1 * lamC d :=
  le_mul_of_one_le_left (lamC_pos hd).le one_lt_exp_one.le

theorem exp_lamC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.exp 1 * lamC d :=
  mul_pos (Real.exp_pos 1) (lamC_pos hd)

theorem exp_lamC_le {d : ℕ} (hd : 2 ≤ d) : Real.exp 1 * lamC d ≤ 17 := by
  have := exp_one_lt
  nlinarith [lamC_le hd, lamC_pos hd]

theorem mul_exp_lamC_le {d : ℕ} (hd : 2 ≤ d) : d * (Real.exp 1 * lamC d) ≤ 36 := by
  have := exp_one_lt
  have h := mul_lamC_le hd
  have h0 : 0 < (d : ℝ) * lamC d := mul_pos (by linarith [two_le_cast hd]) (lamC_pos hd)
  calc d * (Real.exp 1 * lamC d) = Real.exp 1 * (d * lamC d) := by ring
    _ ≤ 2.72 * 12 := mul_le_mul this.le h h0.le (by norm_num)
    _ ≤ 36 := by norm_num

/-! ## The input range -/

theorem qMax_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ qMax d :=
  div_nonneg (exp_lamC_pos hd).le (by linarith [exp_lamC_pos hd])

theorem qMax_le_exp {d : ℕ} (hd : 2 ≤ d) : qMax d ≤ Real.exp 1 * lamC d :=
  div_le_self (exp_lamC_pos hd).le (by linarith [exp_lamC_pos hd])

theorem one_sub_qMax_eq {d : ℕ} (hd : 2 ≤ d) : 1 - qMax d = 1 / (1 + Real.exp 1 * lamC d) := by
  have := exp_lamC_pos hd
  unfold qMax
  field_simp
  ring

theorem one_sub_qMax {d : ℕ} (hd : 2 ≤ d) : 1 / 18 ≤ 1 - qMax d := by
  have := exp_lamC_pos hd
  have := exp_lamC_le hd
  rw [one_sub_qMax_eq hd]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem qMax_le {d : ℕ} (hd : 2 ≤ d) : qMax d ≤ 17 / 18 := by linarith [one_sub_qMax hd]

theorem qMax_lt_one {d : ℕ} (hd : 2 ≤ d) : qMax d < 1 := by linarith [one_sub_qMax hd]

theorem mul_qMax_le {d : ℕ} (hd : 2 ≤ d) : d * qMax d ≤ 36 :=
  (mul_le_mul_of_nonneg_left (qMax_le_exp hd) (Nat.cast_nonneg d)).trans (mul_exp_lamC_le hd)

theorem mul_le_of_le_qMax {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : q ≤ qMax d) : d * q ≤ 36 :=
  (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d)).trans (mul_qMax_le hd)

/-! ## The parent probability -/

section Par

variable {ι : Type} {l l' : ℝ} {s : Finset ι} {q : ι → ℝ}

theorem vac_nonneg (h : ∀ i ∈ s, q i ≤ 1) : 0 ≤ ∏ i ∈ s, (1 - q i) :=
  Finset.prod_nonneg fun i hi => by linarith [h i hi]

theorem vac_pos (h : ∀ i ∈ s, q i < 1) : 0 < ∏ i ∈ s, (1 - q i) :=
  Finset.prod_pos fun i hi => by linarith [h i hi]

theorem vac_le_one (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) : ∏ i ∈ s, (1 - q i) ≤ 1 :=
  Finset.prod_le_one₀ (fun i hi => by linarith [(h i hi).2]) fun i hi => by linarith [(h i hi).1]

theorem odds_nonneg (hl : 0 ≤ l) (h : ∀ i ∈ s, q i ≤ 1) : 0 ≤ l * ∏ i ∈ s, (1 - q i) :=
  mul_nonneg hl (vac_nonneg h)

theorem par_zero (s : Finset ι) (q : ι → ℝ) : par 0 s q = 0 := by simp [par]

theorem par_nonneg (hl : 0 ≤ l) (h : ∀ i ∈ s, q i ≤ 1) : 0 ≤ par l s q :=
  div_nonneg (odds_nonneg hl h) (by linarith [odds_nonneg hl h])

theorem par_lt_one (hl : 0 ≤ l) (h : ∀ i ∈ s, q i ≤ 1) : par l s q < 1 := by
  have := odds_nonneg hl h
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem one_sub_par (hl : 0 ≤ l) (h : ∀ i ∈ s, q i ≤ 1) :
    1 - par l s q = 1 / (1 + l * ∏ i ∈ s, (1 - q i)) := by
  have := odds_nonneg hl h
  unfold par
  field_simp
  ring

theorem div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem par_le_div (hl : 0 ≤ l) (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) : par l s q ≤ l / (1 + l) :=
  div_one_add_mono (odds_nonneg hl fun i hi => (h i hi).2)
    (mul_le_of_le_one_right hl (vac_le_one h))

theorem par_le_self (hl : 0 ≤ l) (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) : par l s q ≤ l :=
  (par_le_div hl h).trans (div_le_self hl (by linarith))

theorem par_le_qMax {d : ℕ} (hl : 0 ≤ l) (hl' : l ≤ Real.exp 1 * lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) : par l s q ≤ qMax d :=
  (par_le_div hl h).trans (div_one_add_mono hl hl')

/-- Slots of input zero can be dropped. -/
theorem par_subset {t : Finset ι} (hst : s ⊆ t) (h : ∀ i ∈ t, i ∉ s → q i = 0) :
    par l t q = par l s q := by
  have : ∏ i ∈ t, (1 - q i) = ∏ i ∈ s, (1 - q i) :=
    (Finset.prod_subset hst fun i hi hs => by rw [h i hi hs, sub_zero]).symm
  simp only [par, this]

theorem par_congr {q' : ι → ℝ} (h : ∀ i ∈ s, q i = q' i) : par l s q = par l s q' := by
  have : ∏ i ∈ s, (1 - q i) = ∏ i ∈ s, (1 - q' i) :=
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  simp only [par, this]

end Par

/-! ## Messages -/

theorem hasDerivAt_artanh {y : ℝ} (hy : |y| < 1) : HasDerivAt Real.artanh (1 / (1 - y ^ 2)) y := by
  have h := abs_lt.1 hy
  have h1 : (0 : ℝ) < 1 + y := by linarith
  have h2 : (0 : ℝ) < 1 - y := by linarith
  have e : Real.artanh =ᶠ[nhds y] fun x => 1 / 2 * (Real.log (1 + x) - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
      Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have a := ((hasDerivAt_id y).const_add 1).log h1.ne'
  have b := ((hasDerivAt_id y).const_sub 1).log h2.ne'
  refine ((a.sub b).const_mul (1 / 2)).congr_deriv ?_
  have h3 : 1 - y ^ 2 ≠ 0 := by nlinarith
  simp only [id]
  field_simp
  ring

/-- `artanh` has slope between `1` and `1 / (1 - m)` on `[0, √m]`. -/
theorem artanh_sub_bounds {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ^ 2 ≤ m) (hm : m < 1) :
    b - a ≤ Real.artanh b - Real.artanh a ∧
      Real.artanh b - Real.artanh a ≤ 1 / (1 - m) * (b - a) := by
  have hr : ∀ x ∈ Set.Icc a b, |x| < 1 ∧ x ^ 2 ≤ m := fun x hx => by
    have h0 : 0 ≤ x := ha.trans hx.1
    have : x ^ 2 ≤ m := (pow_le_pow_left₀ h0 hx.2 2).trans hb
    refine ⟨?_, this⟩
    rw [abs_of_nonneg h0]
    nlinarith
  have hd : ∀ x ∈ Set.Icc a b, HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x :=
    fun x hx => hasDerivAt_artanh (hr x hx).1
  have hc : ContinuousOn Real.artanh (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hs : interior (Set.Icc a b) ⊆ Set.Icc a b := interior_subset
  constructor
  · have := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc
      (fun x hx => (hd x (hs hx)).differentiableAt.differentiableWithinAt) (C := 1) (fun x hx => by
        rw [(hd x (hs hx)).deriv, le_div_iff₀ (by nlinarith [(hr x (hs hx)).2])]
        nlinarith [sq_nonneg x]) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    linarith
  · exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc
      (fun x hx => (hd x (hs hx)).differentiableAt.differentiableWithinAt) (fun x hx => by
        rw [(hd x (hs hx)).deriv]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [(hr x (hs hx)).2]))
      a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

theorem artanh_abs_bounds {a b m : ℝ} (ha : 0 ≤ a) (ham : a ^ 2 ≤ m) (hb : 0 ≤ b) (hbm : b ^ 2 ≤ m)
    (hm : m < 1) : |a - b| ≤ |Real.artanh a - Real.artanh b| ∧
      |Real.artanh a - Real.artanh b| ≤ 1 / (1 - m) * |a - b| := by
  rcases le_total a b with h | h
  · have := artanh_sub_bounds ha h hbm hm
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (Real.artanh a),
      abs_of_nonneg ((sub_nonneg.2 h).trans this.1)]
    exact this
  · have := artanh_sub_bounds hb h ham hm
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg ((sub_nonneg.2 h).trans this.1)]
    exact this

theorem msg_zero (d : ℕ) : msg d 0 = 0 := by simp [msg]

theorem msg_nonneg (d : ℕ) (p : ℝ) : 0 ≤ msg d p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.artanh_nonneg (Real.sqrt_nonneg _))

/-- The message and `x = √(d p)` are comparable, uniformly in `d`. -/
theorem msg_abs_bounds (d : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 17 / 18) (hq : 0 ≤ q)
    (hq' : q ≤ 17 / 18) : |√(d * p) - √(d * q)| ≤ |msg d p - msg d q| ∧
      |msg d p - msg d q| ≤ 18 * |√(d * p) - √(d * q)| := by
  have h := artanh_abs_bounds (m := 17 / 18) (Real.sqrt_nonneg p) (by rwa [Real.sq_sqrt hp])
    (Real.sqrt_nonneg q) (by rwa [Real.sq_sqrt hq]) (by norm_num)
  have hd := Real.sqrt_nonneg (d : ℝ)
  have e1 : |√(d * p) - √(d * q)| = √(d : ℝ) * |√p - √q| := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d), ← mul_sub, abs_mul,
      abs_of_nonneg hd]
  have e2 : |msg d p - msg d q| = √(d : ℝ) * |Real.artanh √p - Real.artanh √q| := by
    rw [msg, msg, ← mul_sub, abs_mul, abs_of_nonneg hd]
  rw [e1, e2]
  refine ⟨mul_le_mul_of_nonneg_left h.1 hd, ?_⟩
  have := mul_le_mul_of_nonneg_left h.2 hd
  calc _ ≤ _ := this
    _ = _ := by ring

theorem msg_le {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ qMax d) : msg d q ≤ 108 := by
  have h := (msg_abs_bounds d hq (hq'.trans (qMax_le hd)) le_rfl (by norm_num)).2
  rw [msg_zero, sub_zero, mul_zero, Real.sqrt_zero, sub_zero, abs_of_nonneg (msg_nonneg d q),
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have : √(d * q) ≤ 6 := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (mul_le_of_le_qMax hd hq')
  linarith

theorem abs_msg_sub_le {d : ℕ} (hd : 2 ≤ d) {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ qMax d)
    (hq : 0 ≤ q ∧ q ≤ qMax d) : |msg d p - msg d q| ≤ 108 := by
  have := msg_le hd hp.1 hp.2
  have := msg_le hd hq.1 hq.2
  have := msg_nonneg d p
  have := msg_nonneg d q
  rw [abs_le]; constructor <;> linarith

end CriticalMixing.HardCoreUpper.Recursion
