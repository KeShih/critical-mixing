import CriticalMixing.HardCore.Upper.Recursion.Marginal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Squared contraction and its deficit

`squaredContraction : SquaredContraction` is Lemma 4.1. Write `S = ∑ q_i`, `P = ∏ (1 - q_i)` and
`v = (d - S) / (d - 1)`. The arithmetic-geometric mean inequality reduces the claim to
`1 - v^d (d + 1 - d v) ≥ c (S - 1)²`, and the left side is exactly `(1 - v)² ∑_{k < d} (k + 1) v^k`
(the same one-variable inequality as `pow_mul_tangent_le_one` in
`critical-counting/lean/CriticalCounting/HardCore/Contraction.lean`, here with its remainder).
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

/-- The tangent inequality for `v ↦ v^(n+1)` at `1` with a quadratic remainder. -/
theorem tangent_remainder {v κ : ℝ} {d : ℕ} (hκ : 0 ≤ κ) (hv : ∀ k < d, κ ≤ v ^ k) :
    ∀ n ≤ d, v ^ n * ((n : ℝ) + 1 - n * v) ≤ 1 - (1 - v) ^ 2 * (κ * n ^ 2 / 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hv n (by omega)
    have h3 : 0 ≤ (1 - v) ^ 2 := sq_nonneg _
    have e : v ^ (n + 1) * (((n + 1 : ℕ) : ℝ) + 1 - (n + 1 : ℕ) * v) =
        v ^ n * ((n : ℝ) + 1 - n * v) - (1 - v) ^ 2 * ((n + 1) * v ^ n) := by
      push_cast; ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : κ * ((n + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ κ * n ^ 2 / 2 + (n + 1) * v ^ n := by
      push_cast
      have : (n + 1) * κ ≤ (n + 1) * v ^ n := mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left h4 h3
    nlinarith

section

variable {ι : Type} {d : ℕ} {s : Finset ι} {q : ι → ℝ}

theorem sum_le_mul_qMax (hd : 2 ≤ d) (hs : s.card ≤ d) (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) :
    ∑ i ∈ s, q i ≤ d * qMax d := by
  calc ∑ i ∈ s, q i ≤ ∑ _i ∈ s, qMax d := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * qMax d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (qMax_nonneg hd)

/-- The arithmetic-geometric mean inequality on `d` slots, where missing slots have input zero. -/
theorem vac_le_mean_pow (hs : s.card ≤ d) (h : ∀ i ∈ s, q i ≤ 1) (hS : ∑ i ∈ s, q i < d) :
    ∏ i ∈ s, (1 - q i) ≤ (1 - (∑ i ∈ s, q i) / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · have : s = ∅ := Finset.card_eq_zero.1 (by omega)
      simp [this] at hS
    · exact_mod_cast h0
  set S := ∑ i ∈ s, q i
  set a := 1 - S / d
  have ha : 0 < a := by
    have : S / d < 1 := (div_lt_one hd0).2 hS
    simp only [a]; linarith
  have key : ∀ y : ℝ, y ≤ a * Real.exp (y / a - 1) := fun y => by
    have h1 := Real.add_one_le_exp (y / a - 1)
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    rwa [sub_add_cancel, mul_div_cancel₀ _ ha.ne'] at h2
  have h1 : ∏ i ∈ s, (1 - q i) ≤ a ^ s.card * Real.exp (∑ i ∈ s, ((1 - q i) / a - 1)) := by
    rw [Real.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i hi => by linarith [h i hi]) fun i _ => key _
  have h2 : 1 ≤ (a * Real.exp (1 / a - 1)) ^ (d - s.card) := one_le_pow₀ (key 1)
  have h0 : 0 ≤ a ^ s.card * Real.exp (∑ i ∈ s, ((1 - q i) / a - 1)) := by positivity
  refine h1.trans ((le_mul_of_one_le_right h0 h2).trans (le_of_eq ?_))
  have e1 : ∑ i ∈ s, ((1 - q i) / a - 1) = (s.card - S) / a - s.card := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    simp [S]
  have e2 : (s.card - S) / a - s.card + ((d - s.card : ℕ) : ℝ) * (1 / a - 1) = 0 := by
    rw [Nat.cast_sub hs]
    have : (d : ℝ) - S = a * d := by simp only [a]; field_simp
    field_simp
    linarith
  rw [mul_pow, ← Real.exp_natCast_mul, e1, mul_mul_mul_comm, ← pow_add, ← Real.exp_add, e2,
    Nat.add_sub_cancel' hs, Real.exp_zero, mul_one]

/-- The gap inequality at the critical activity, with its deficit. -/
theorem gap (hd : 2 ≤ d) (hs : s.card ≤ d) (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) :
    lamC d * (∏ i ∈ s, (1 - q i)) * (d * ∑ i ∈ s, q i - 1) ≤
      1 - Real.exp (-36) / 2 * (∑ i ∈ s, q i - 1) ^ 2 := by
  have hd2 := two_le_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlam := lamC_pos hd
  have hm := qMax_lt_one hd
  have hSle := sum_le_mul_qMax hd hs h
  have hS0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i hi => (h i hi).1
  have hP0 : 0 ≤ ∏ i ∈ s, (1 - q i) := vac_nonneg fun i hi => (h i hi).2.trans hm.le
  have hκ : Real.exp (-36) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hκ0 := Real.exp_pos (-36)
  have hSd : ∑ i ∈ s, q i < d := by nlinarith
  have hamgm := vac_le_mean_pow hs (fun i hi => (h i hi).2.trans hm.le) hSd
  set S := ∑ i ∈ s, q i
  set P := ∏ i ∈ s, (1 - q i)
  by_cases hneg : d * S - 1 ≤ 0
  · have h1 : lamC d * P * (d * S - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam.le hP0) hneg
    have h2 : S ≤ 1 := by nlinarith
    have h3 : (S - 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  push Not at hneg
  set a := 1 - S / d with ha
  set v := (d - S) / ((d : ℝ) - 1) with hv
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have haq : 1 - qMax d ≤ a := by
    have : S / d ≤ qMax d := by rw [div_le_iff₀ hd0, mul_comm]; exact hSle
    simp only [a]; linarith
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by have := div_nonneg hS0 hd0.le; simp only [a]; linarith
  have hva : a * d = v * (d - 1) := by
    rw [hv, ha]; field_simp
  have hav : a ≤ v := by
    have hv0 : 0 ≤ v := div_nonneg (by linarith) hd1.le
    nlinarith
  have hpow : ∀ k < d, Real.exp (-36) ≤ v ^ k := fun k hk => by
    calc Real.exp (-36) ≤ Real.exp (-(d * (Real.exp 1 * lamC d))) :=
          Real.exp_le_exp.2 (by linarith [mul_exp_lamC_le hd])
      _ ≤ (1 - qMax d) ^ d := exp_le_pow_qMax hd d
      _ ≤ a ^ d := pow_le_pow_left₀ (by linarith) haq d
      _ ≤ a ^ k := pow_le_pow_of_le_one ha0.le ha1 hk.le
      _ ≤ v ^ k := pow_le_pow_left₀ ha0.le hav k
  have htan := tangent_remainder hκ0.le hpow d le_rfl
  have hSv : S = d - v * (d - 1) := by rw [hv]; field_simp; ring
  have key : lamC d * a ^ d * (d * S - 1) = v ^ d * ((d : ℝ) + 1 - d * v) := by
    have e1 : a = v * (d - 1) / d := by rw [← hva]; field_simp
    rw [e1, hSv]
    unfold lamC
    rw [div_pow, mul_pow, pow_succ]
    field_simp
    ring
  have hlast : Real.exp (-36) / 2 * (S - 1) ^ 2 ≤
      (1 - v) ^ 2 * (Real.exp (-36) * d ^ 2 / 2) := by
    have e : (S - 1) ^ 2 = (1 - v) ^ 2 * ((d : ℝ) - 1) ^ 2 := by rw [hSv]; ring
    rw [e]
    have h1 : ((d : ℝ) - 1) ^ 2 ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sq_nonneg (1 - v)) (by positivity : (0 : ℝ) ≤ Real.exp (-36) / 2))
    nlinarith
  calc lamC d * P * (d * S - 1) ≤ lamC d * a ^ d * (d * S - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamgm hlam.le) hneg.le
    _ = _ := key
    _ ≤ _ := by linarith

/-- The constant `K` in the bounds below. -/
def Ks : ℝ := 98 / Real.exp (-36)

theorem Ks_ge : 98 ≤ Ks := by
  have h0 := Real.exp_pos (-36)
  have h1 : Real.exp (-36) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Ks, le_div_iff₀ h0]
  nlinarith

/-- The squared deficit `L₂ = 1 - d p S` controls `(S - 1)²` and the missing activity. -/
theorem deficit_bounds (hd : 2 ≤ d) (hs : s.card ≤ d) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) :
    (∑ i ∈ s, q i - 1) ^ 2 ≤ Ks * (1 - d * par l s q * ∑ i ∈ s, q i) ∧
      1 - l / lamC d ≤ 7 * (1 - d * par l s q * ∑ i ∈ s, q i) := by
  have hlam := lamC_pos hd
  have hgap := gap hd hs h
  have hm := qMax_lt_one hd
  have hS0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i hi => (h i hi).1
  have hP0 : 0 ≤ ∏ i ∈ s, (1 - q i) := vac_nonneg fun i hi => (h i hi).2.trans hm.le
  have hP1 : ∏ i ∈ s, (1 - q i) ≤ 1 := vac_le_one fun i hi => ⟨(h i hi).1, (h i hi).2.trans hm.le⟩
  have h6 := lamC_le hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S := ∑ i ∈ s, q i
  set P := ∏ i ∈ s, (1 - q i) with hP
  set r := l / lamC d with hr
  have hlr : l = r * lamC d := by rw [hr]; field_simp
  have hr0 : 0 ≤ r := div_nonneg hl hlam.le
  have hr1 : r ≤ 1 := (div_le_one hlam).2 hl'
  have hlP : 0 ≤ l * P := mul_nonneg hl hP0
  have hlP6 : l * P ≤ 6 := by nlinarith
  have hLP6 : lamC d * P ≤ 6 := by nlinarith
  set Y := 1 - lamC d * P * (d * S - 1) with hY
  have hκ0 := Real.exp_pos (-36)
  have hYlo : Real.exp (-36) / 2 * (S - 1) ^ 2 ≤ Y := by linarith
  have hY0 : 0 ≤ Y := le_trans (by positivity) hYlo
  have hY7 : Y ≤ 7 := by
    have : 0 ≤ lamC d * P * (d * S) := by positivity
    rw [hY]; nlinarith
  have e : 1 - d * par l s q * S = ((1 - r) + r * Y) / (1 + l * P) := by
    rw [par, ← hP, hY, hlr]
    rw [hlr] at hlP
    field_simp
    ring
  have h7 : ((1 - r) + r * Y) / 7 ≤ 1 - d * par l s q * S := by
    rw [e]
    exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
  constructor
  · have h1 : Y / 7 ≤ (1 - r) + r * Y := by nlinarith
    have h2 : Real.exp (-36) * (S - 1) ^ 2 ≤ 98 * (1 - d * par l s q * S) := by linarith
    rw [Ks, div_mul_eq_mul_div, le_div_iff₀ hκ0]
    linarith
  · nlinarith

theorem deficit_nonneg (hd : 2 ≤ d) (hs : s.card ≤ d) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) : 0 ≤ 1 - d * par l s q * ∑ i ∈ s, q i := by
  have h1 := (deficit_bounds hd hs hl hl' h).2
  have h2 : l / lamC d ≤ 1 := (div_le_one (lamC_pos hd)).2 hl'
  linarith

theorem mul_par_le (hd : 2 ≤ d) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) : d * par l s q ≤ 12 :=
  (mul_le_mul_of_nonneg_left ((par_le_self hl fun i hi => ⟨(h i hi).1,
    (h i hi).2.trans (qMax_lt_one hd).le⟩).trans hl') (Nat.cast_nonneg d)).trans (mul_lamC_le hd)

/-- The first part of (4.4) for the distance of `d p` from `1`. -/
theorem deficit_parent (hd : 2 ≤ d) (hs : s.card ≤ d) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) :
    (d * par l s q - 1) ^ 2 ≤ 289 * Ks * (1 - d * par l s q * ∑ i ∈ s, q i) := by
  have hb := (deficit_bounds hd hs hl hl' h).1
  have h0 := deficit_nonneg hd hs hl hl' h
  have hp : 0 ≤ d * par l s q := mul_nonneg (Nat.cast_nonneg d)
    (par_nonneg hl fun i hi => (h i hi).2.trans (qMax_lt_one hd).le)
  have hp' := mul_par_le hd hl hl' h
  have hS0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i hi => (h i hi).1
  have hK := Ks_ge
  set S := ∑ i ∈ s, q i
  set x := d * par l s q
  set L := 1 - x * S with hL
  have hL1 : L ≤ 1 := by nlinarith [mul_nonneg hp hS0]
  have e : x - 1 = x * (1 - S) - L := by rw [hL]; ring
  have h1 : (x - 1) ^ 2 ≤ 2 * (x ^ 2 * (S - 1) ^ 2) + 2 * L ^ 2 := by
    rw [e]; nlinarith [sq_nonneg (x * (1 - S) + L)]
  have h2 : x ^ 2 * (S - 1) ^ 2 ≤ 144 * (Ks * L) :=
    mul_le_mul (by nlinarith) hb (sq_nonneg _) (by norm_num)
  have h3 : L ^ 2 ≤ L := by nlinarith
  have h4 : 98 * L ≤ Ks * L := mul_le_mul_of_nonneg_right hK h0
  nlinarith

/-- Cauchy-Schwarz: `(1 - L₁)² ≤ 1 - L₂`. -/
theorem sum_sqrt_sq_le (hs : s.card ≤ d) {p : ℝ} (hp : 0 ≤ p) (h : ∀ i ∈ s, 0 ≤ q i) :
    (∑ i ∈ s, √(p * q i)) ^ 2 ≤ d * p * ∑ i ∈ s, q i := by
  have hS0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg h
  calc (∑ i ∈ s, √(p * q i)) ^ 2 ≤ s.card * ∑ i ∈ s, √(p * q i) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = s.card * (p * ∑ i ∈ s, q i) := by
        rw [Finset.mul_sum s q p]
        congr 1
        exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg hp (h i hi))
    _ ≤ d * (p * ∑ i ∈ s, q i) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (mul_nonneg hp hS0)
    _ = _ := by ring

/-- The last part of (4.4), in the variables `x_i = √(d q_i)`. -/
theorem deficit_inputs (hd : 2 ≤ d) (hs : s.card ≤ d) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (h : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) (hL : 1 - ∑ i ∈ s, √(par l s q * q i) < 1 / 4) :
    ∑ i ∈ s, (√(d * q i) - 1) ^ 2 + (d - s.card) ≤
      d * (64 * (579 * Ks) * (1 - ∑ i ∈ s, √(par l s q * q i))) := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hp0 : 0 ≤ par l s q := par_nonneg hl fun i hi => (h i hi).2.trans (qMax_lt_one hd).le
  have hcs := sum_sqrt_sq_le hs hp0 fun i hi => (h i hi).1
  have hpar := deficit_parent hd hs hl hl' h
  have h0 := deficit_nonneg hd hs hl hl' h
  have hp' := mul_par_le hd hl hl' h
  have hS36 := (sum_le_mul_qMax hd hs h).trans (mul_qMax_le hd)
  have hS0 : 0 ≤ ∑ i ∈ s, q i := Finset.sum_nonneg fun i hi => (h i hi).1
  have hK := Ks_ge
  have e1 : ∑ i ∈ s, √(par l s q * q i) = √(d * par l s q) * (∑ i ∈ s, √(d * q i)) / d := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.sqrt_mul (by positivity),
      show d * par l s q * (d * q i) = (d : ℝ) ^ 2 * (par l s q * q i) by ring,
      Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq hd0.le, mul_div_cancel_left₀ _ hd0.ne']
  have e2 : ∑ i ∈ s, (√(d * q i) - 1) ^ 2 + (d - s.card) =
      d * (∑ i ∈ s, q i + 1 - 2 * ((∑ i ∈ s, √(d * q i)) / d)) := by
    have : ∑ i ∈ s, (√(d * q i) - 1) ^ 2 =
        ∑ i ∈ s, (d * q i - 2 * √(d * q i) + 1) :=
      Finset.sum_congr rfl fun i hi => by
        have := Real.sq_sqrt (mul_nonneg hd0.le (h i hi).1)
        nlinarith
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
    ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ hd0.le
  rw [mul_div_assoc] at e1
  have hx2 : √(d * par l s q) ^ 2 = d * par l s q := Real.sq_sqrt (mul_nonneg hd0.le hp0)
  have hx0 := Real.sqrt_nonneg (d * par l s q)
  rw [← hx2] at hpar h0 hp' hcs
  set S := ∑ i ∈ s, q i
  set A := ∑ i ∈ s, √(par l s q * q i)
  set x := √(d * par l s q)
  set m := (∑ i ∈ s, √(d * q i)) / d
  have hA : 3 / 4 < A := by linarith
  have hA1 : A ^ 2 ≤ 1 := by linarith
  have hx : 1 / 64 ≤ x ^ 2 := by nlinarith
  have hx' : 1 / 8 ≤ x := by nlinarith
  have hx4 : x ≤ 4 := by nlinarith
  have h1 : (x - 1) ^ 2 ≤ (x ^ 2 - 1) ^ 2 := by
    have : (x ^ 2 - 1) ^ 2 = (x - 1) ^ 2 * (x + 1) ^ 2 := by ring
    rw [this]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have h2 : 1 - x ^ 2 * S ≤ 2 * (1 - A) := by nlinarith [sq_nonneg (1 - A)]
  have hA0 : 0 ≤ 1 - A := by nlinarith
  have h3 : x ^ 2 * (S + 1 - 2 * m) ≤ 579 * Ks * (1 - A) := by
    have e3 : x ^ 2 * (S + 1 - 2 * m) = x ^ 2 * S - 1 + (x - 1) ^ 2 + 2 * x * (1 - A) := by
      rw [e1]; ring
    have h4 : 2 * x * (1 - A) ≤ 8 * (1 - A) := mul_le_mul_of_nonneg_right (by linarith) hA0
    have h5 : 289 * Ks * (1 - x ^ 2 * S) ≤ 289 * Ks * (2 * (1 - A)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : 98 * (1 - A) ≤ Ks * (1 - A) := mul_le_mul_of_nonneg_right hK hA0
    rw [e3]
    nlinarith
  by_cases hm : S + 1 - 2 * m ≤ 0
  · exact hm.trans (mul_nonneg (by linarith) hA0)
  · push Not at hm
    have := mul_le_mul_of_nonneg_right hx hm.le
    linarith

end

/-- Lemma 4.1. -/
theorem _root_.CriticalMixing.HardCoreUpper.squaredContraction : SquaredContraction := by
  have hK := Ks_ge
  refine ⟨1 / (13000000 * Ks), by positivity, ?_⟩
  intro d hd ι s hs l q hl hl' h
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hp0 : 0 ≤ par l s q := par_nonneg hl fun i hi => (h i hi).2.trans (qMax_lt_one hd).le
  have hcs := sum_sqrt_sq_le hs hp0 fun i hi => (h i hi).1
  have h0 := deficit_nonneg hd hs hl hl' h
  have hL12 : 1 - d * par l s q * ∑ i ∈ s, q i ≤ 2 * (1 - ∑ i ∈ s, √(par l s q * q i)) := by
    nlinarith [sq_nonneg (1 - ∑ i ∈ s, √(par l s q * q i))]
  have hK0 : 0 < 13000000 * Ks := by linarith
  refine ⟨?_, hL12, ?_⟩
  · have h1 := deficit_parent hd hs hl hl' h
    have h2 := (deficit_bounds hd hs hl hl' h).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    nlinarith
  · set L := 1 - ∑ i ∈ s, √(par l s q * q i)
    have hL0 : 0 ≤ L := by linarith
    have hcard : (0 : ℝ) ≤ d - s.card := sub_nonneg.2 (by exact_mod_cast hs)
    have hu : (1 : ℝ) / d ≤ 17 / 18 := by
      rw [div_le_iff₀ hd0]; linarith [two_le_cast hd]
    have hu0 : (0 : ℝ) ≤ 1 / d := by positivity
    have e1 : (d : ℝ) * (1 / d) = 1 := by field_simp
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hK0 hd0), one_mul]
    by_cases hL : L < 1 / 4
    · have h1 := deficit_inputs hd hs hl hl' h hL
      have h2 : ∑ i ∈ s, (msg d (q i) - msg d (1 / d)) ^ 2 ≤
          324 * ∑ i ∈ s, (√(d * q i) - 1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have := (msg_abs_bounds d (h i hi).1 ((h i hi).2.trans (qMax_le hd)) hu0 hu).2
        rw [e1, Real.sqrt_one] at this
        calc _ = |msg d (q i) - msg d (1 / d)| ^ 2 := (sq_abs _).symm
          _ ≤ (18 * |√(d * q i) - 1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = _ := by rw [mul_pow, sq_abs]; norm_num
      have h3 : 0 ≤ d * (Ks * L) := by positivity
      nlinarith
    · push Not at hL
      have h2 : ∑ i ∈ s, (msg d (q i) - msg d (1 / d)) ^ 2 ≤ s.card * 11664 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have h3 := msg_le hd (h i hi).1 (h i hi).2
        have h4 := msg_nonneg d (q i)
        have h5 := (msg_abs_bounds d hu0 hu le_rfl (by norm_num)).2
        have h6 := msg_nonneg d (1 / d : ℝ)
        rw [e1, msg_zero, mul_zero, Real.sqrt_zero, Real.sqrt_one, sub_zero, sub_zero, abs_one,
          abs_of_nonneg h6] at h5
        nlinarith
      have h3 : (98 : ℝ) * (1 / 4) ≤ Ks * L := mul_le_mul hK hL (by norm_num) (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hd0.le
      nlinarith

end CriticalMixing.HardCoreUpper.Recursion
