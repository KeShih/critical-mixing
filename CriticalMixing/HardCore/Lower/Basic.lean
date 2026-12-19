import CriticalMixing.Core.Interfaces
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Constants of the critical hard-core model and factorial bounds

`lam d` is the critical activity at degree `d + 1` and `Lam d` is the critical growth rate per label.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- The critical activity at degree `d + 1`. -/
def lam (d : ℕ) : ℝ := (d : ℝ) ^ d / ((d : ℝ) - 1) ^ (d + 1)

/-- The critical exponential growth rate per base label. -/
def Lam (d : ℕ) : ℝ :=
  (d : ℝ) ^ (2 * d) * (d + 1) / (((d : ℝ) - 1) ^ (d + 1) * ((d : ℝ) + 1) ^ d)

lemma lambdaC_succ (d : ℕ) : lambdaC (d + 1) = lam d := by
  unfold lambdaC lam
  have h1 : ((d + 1 : ℕ) : ℝ) - 1 = d := by push_cast; ring
  have h2 : ((d + 1 : ℕ) : ℝ) - 2 = d - 1 := by push_cast; ring
  rw [h1, h2, Nat.add_sub_cancel]

variable {d : ℕ}

lemma two_le_cast (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

lemma lam_pos (hd : 2 ≤ d) : 0 < lam d := by
  have := two_le_cast hd
  have h : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold lam; positivity

lemma Lam_pos (hd : 2 ≤ d) : 0 < Lam d := by
  have := two_le_cast hd
  have h : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold Lam; positivity

/-- `(d / (d-1))^d ≤ e^2`. -/
lemma ratio_pow_le (hd : 2 ≤ d) : ((d : ℝ) / (d - 1)) ^ d ≤ 8 := by
  have h2 := two_le_cast hd
  have h : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : (d : ℝ) / (d - 1) ≤ exp (1 / ((d : ℝ) - 1)) := by
    have := add_one_le_exp (1 / ((d : ℝ) - 1))
    have e : (d : ℝ) / (d - 1) = 1 / ((d : ℝ) - 1) + 1 := by field_simp; ring
    rw [e]; exact this
  calc ((d : ℝ) / (d - 1)) ^ d ≤ (exp (1 / ((d : ℝ) - 1))) ^ d := by
        apply pow_le_pow_left₀ _ h1; positivity
    _ = exp (d * (1 / ((d : ℝ) - 1))) := by rw [← exp_natCast_mul]
    _ ≤ exp 2 := by
        apply exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ h]; linarith
    _ ≤ 8 := by
        have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        have := exp_one_lt_d9
        have h0 := exp_pos 1
        rw [e]; nlinarith

lemma lam_eq (hd : 2 ≤ d) : lam d = ((d : ℝ) / (d - 1)) ^ d / (d - 1) := by
  have h2 := two_le_cast hd
  have h : ((d : ℝ) - 1) ≠ 0 := by linarith
  unfold lam; rw [div_pow, pow_succ]; field_simp

lemma lam_mul_le (hd : 2 ≤ d) : lam d * (d + 1) ≤ 24 := by
  have h2 := two_le_cast hd
  have h : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h8 := ratio_pow_le hd
  rw [lam_eq hd, div_mul_eq_mul_div, div_le_iff₀ h]
  have : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  nlinarith

lemma one_le_lam_mul (hd : 2 ≤ d) : 1 ≤ lam d * (d + 1) := by
  have h2 := two_le_cast hd
  have h : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : (1 : ℝ) ≤ ((d : ℝ) / (d - 1)) ^ d := by
    apply one_le_pow₀
    rw [le_div_iff₀ h]; linarith
  rw [lam_eq hd, div_mul_eq_mul_div, le_div_iff₀ h]
  nlinarith

lemma lam_le (hd : 2 ≤ d) : lam d ≤ 8 := by
  have h2 := two_le_cast hd
  have := lam_mul_le hd
  have := lam_pos hd
  nlinarith

/-- `x log x`. -/
def ell (x : ℝ) : ℝ := x * log x

@[simp] lemma ell_zero : ell 0 = 0 := by simp [ell]

lemma ell_mul {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : ell (c * x) = c * ell x + x * ell c := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · unfold ell; rw [log_mul hc.ne' hx.ne']; ring

lemma div_exp_pow (n : ℕ) : ((n : ℝ) / exp 1) ^ n = exp (ell n - n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) / exp 1 = exp (log n - 1) := by rw [exp_sub, exp_log h]
    rw [this, ← exp_natCast_mul]; unfold ell; ring_nf

lemma factorial_lower (n : ℕ) : √((n : ℝ) + 1) * exp (ell n - n) ≤ (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_trans ?_ (Stirling.le_factorial_stirling n)
    rw [div_exp_pow]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := pi_gt_three
    gcongr
    nlinarith

lemma factorial_upper (n : ℕ) :
    (n.factorial : ℝ) ≤ 3 * (√((n : ℝ) + 1) * exp (ell n - n)) := by
  have he : exp 1 ≤ 3 := by have := exp_one_lt_d9; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h1
    unfold Stirling.stirlingSeq at h1
    rw [div_exp_pow] at h1
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hp : 0 < √(2 * ((k + 1 : ℕ) : ℝ)) * exp (ell ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      positivity
    rw [div_le_iff₀ hp, Real.sqrt_mul (by norm_num)] at h1
    have h2 : (0 : ℝ) < √2 := by positivity
    have e : exp 1 / √2 * (√2 * √((k + 1 : ℕ) : ℝ) * exp (ell ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)))
        = exp 1 * (√((k + 1 : ℕ) : ℝ) * exp (ell ((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))) := by
      field_simp
    rw [e] at h1
    refine h1.trans ?_
    gcongr
    linarith

end CriticalMixing.HCLower
