import CriticalMixing.HardCore.Lower.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The exponent of the pairing

`J L K r` is `L` times the mutual information of the occupations at the two ends of a paired half-edge, when
`K` of the `L` half-edges are occupied and `r` of them are paired with occupied ones. It is nonnegative, and
quadratic in the deviation of `r` from `K^2 / L`.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- `C(a+b, a) a! b! = (a+b)!`. -/
lemma choose_fac (a b : ℕ) :
    (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
  have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rwa [Nat.add_sub_cancel_left] at this

/-- The cost `x log (x / y) - x + y` of a cell count `x` with reference value `y`. -/
def cell (x y : ℝ) : ℝ := ell x - x * log y - x + y

/-- Each cell costs at least a quadratic amount. -/
lemma cell_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x - y) ^ 2 / (2 * max x y) ≤ cell x y := by
  rcases hx.eq_or_lt with rfl | hx
  · have : max 0 y = y := max_eq_right hy.le
    rw [this]; unfold cell
    have e : (0 - y) ^ 2 / (2 * y) = y / 2 := by field_simp; ring
    rw [e]; simp; linarith
  · have e : cell x y = x * log (x / y) - x + y := by
      unfold cell ell; rw [log_div hx.ne' hy.ne']; ring
    rw [e]
    rcases le_total y x with h | h
    · rw [max_eq_left h]
      have h1 := le_log_one_add_of_nonneg (x := x / y - 1) (by
        rw [sub_nonneg, le_div_iff₀ hy]; linarith)
      have e1 : 2 * (x / y - 1) / (x / y - 1 + 2) = 2 * (x - y) / (x + y) := by
        have : x + y ≠ 0 := by positivity
        have h3 : x / y - 1 + 2 = (x + y) / y := by field_simp; ring
        rw [h3]; field_simp
      rw [e1, show 1 + (x / y - 1) = x / y by ring] at h1
      have h2 : x * (2 * (x - y) / (x + y)) ≤ x * log (x / y) := by gcongr
      have h3 : x * (2 * (x - y) / (x + y)) - x + y = (x - y) ^ 2 / (x + y) := by
        have : x + y ≠ 0 := by positivity
        field_simp; ring
      have h4 : (x - y) ^ 2 / (2 * x) ≤ (x - y) ^ 2 / (x + y) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity); linarith
      linarith
    · rw [max_eq_right h]
      have hyx : 0 ≤ log (y / x) := log_nonneg (by rw [le_div_iff₀ hx]; linarith)
      have h1 := self_le_sinh_iff.mpr hyx
      rw [sinh_eq, exp_neg, exp_log (by positivity)] at h1
      have h2 : log (x / y) = -log (y / x) := by
        rw [← log_inv, inv_div]
      have h3 : x * log (y / x) ≤ x * ((y / x - (y / x)⁻¹) / 2) := by gcongr
      have h4 : x * ((y / x - (y / x)⁻¹) / 2) = (y - x ^ 2 / y) / 2 := by field_simp
      have h5 : (x - y) ^ 2 / (2 * y) = -((y - x ^ 2 / y) / 2) - x + y := by field_simp; ring
      rw [h2, h5]; linarith

lemma cell_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ cell x y :=
  le_trans (by have := le_max_right x y; positivity) (cell_lower hx hy)

/-- The exponent of the pairing. -/
def J (L K r : ℝ) : ℝ :=
  ell L - 2 * ell K - 2 * ell (L - K) + ell r + 2 * ell (K - r) + ell (L - 2 * K + r)

variable {L K r : ℝ}

lemma J_eq_cells (hK : 0 < K) (hKL : K < L) :
    J L K r = cell r (K ^ 2 / L) + 2 * cell (K - r) (K * (L - K) / L)
      + cell (L - 2 * K + r) ((L - K) ^ 2 / L) := by
  have hL : 0 < L := hK.trans hKL
  have hLK : 0 < L - K := by linarith
  have e1 : log (K ^ 2 / L) = 2 * log K - log L := by
    rw [log_div (by positivity) hL.ne', log_pow]; push_cast; ring
  have e2 : log (K * (L - K) / L) = log K + log (L - K) - log L := by
    rw [log_div (by positivity) hL.ne', log_mul hK.ne' hLK.ne']
  have e3 : log ((L - K) ^ 2 / L) = 2 * log (L - K) - log L := by
    rw [log_div (by positivity) hL.ne', log_pow]; push_cast; ring
  unfold J cell
  rw [e1, e2, e3]
  have e4 : K ^ 2 / L + 2 * (K * (L - K) / L) + (L - K) ^ 2 / L = L := by field_simp; ring
  unfold ell
  linear_combination -e4

/-- `J` controls the deviation of `r` from its central value. -/
lemma J_lower (hK : 0 < K) (hKL : K < L) (h0 : 0 ≤ r) (h1 : r ≤ K) (h2 : 0 ≤ L - 2 * K + r) :
    (r - K ^ 2 / L) ^ 2 / (2 * max r (K ^ 2 / L)) ≤ J L K r := by
  have hL : 0 < L := hK.trans hKL
  have hLK : 0 < L - K := by linarith
  rw [J_eq_cells hK hKL]
  have c1 := cell_lower h0 (y := K ^ 2 / L) (by positivity)
  have c2 := cell_nonneg (x := K - r) (y := K * (L - K) / L) (by linarith) (by positivity)
  have c3 := cell_nonneg (x := L - 2 * K + r) (y := (L - K) ^ 2 / L) h2 (by positivity)
  linarith

lemma J_nonneg (hK : 0 < K) (hKL : K < L) (h0 : 0 ≤ r) (h1 : r ≤ K) (h2 : 0 ≤ L - 2 * K + r) :
    0 ≤ J L K r := by
  refine le_trans ?_ (J_lower hK hKL h0 h1 h2)
  have := le_max_left r (K ^ 2 / L)
  positivity

/-- `J` is of order `L` when more than three quarters of the vacant half-edges have an occupied partner. -/
lemma J_lower_far (hK : 0 < K) (hKL : 2 * K ≤ L) (h0 : 0 ≤ r) (h1 : r ≤ K)
    (h3 : 3 / 4 * (L - K) ≤ K - r) : L / 32 ≤ J L K r := by
  have hL : 0 < L := by linarith
  have hLK : 0 < L - K := by linarith
  have h2 : 0 ≤ L - 2 * K + r := by linarith
  rw [J_eq_cells hK (by linarith)]
  have c1 := cell_nonneg h0 (y := K ^ 2 / L) (by positivity)
  have c3 := cell_nonneg (x := L - 2 * K + r) (y := (L - K) ^ 2 / L) h2 (by positivity)
  have c2 := cell_lower (x := K - r) (y := K * (L - K) / L) (by linarith) (by positivity)
  have hy : K * (L - K) / L ≤ (L - K) / 2 := by
    rw [div_le_div_iff₀ hL (by norm_num)]; nlinarith
  have hm : max (K - r) (K * (L - K) / L) ≤ L - K := max_le (by linarith) (by linarith)
  have hm0 : 0 < max (K - r) (K * (L - K) / L) := lt_max_of_lt_right (by positivity)
  have h4 : (L - K) / 4 ≤ K - r - K * (L - K) / L := by linarith
  have h5 : ((L - K) / 4) ^ 2 ≤ (K - r - K * (L - K) / L) ^ 2 := by gcongr
  have h6 : (L - K) / 32 ≤ (K - r - K * (L - K) / L) ^ 2 / (2 * max (K - r) (K * (L - K) / L)) := by
    rw [le_div_iff₀ (by positivity)]
    calc (L - K) / 32 * (2 * max (K - r) (K * (L - K) / L)) ≤ (L - K) / 32 * (2 * (L - K)) := by
          gcongr
      _ = ((L - K) / 4) ^ 2 := by ring
      _ ≤ _ := h5
  linarith

end CriticalMixing.HCLower
