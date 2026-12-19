import CriticalMixing.HardCore.Upper.Setup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The tree calculation (8.1)

On the critical tree with one subtree removed at distance `j` below the root, `pT b j` is the root
marginal and `√(pT b j / b) * BT b j` is the remaining derivative mass, where `b = 1 / d`.
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper.Candidates

/-- The root marginal when the subtree at distance `j` is removed. -/
def pT (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => b * (1 - pT b j) / ((1 - b) ^ 2 + b * (1 - pT b j))

/-- The normalized remaining mass `B_j`. -/
def BT (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 1 - b + pT b j * BT b j

/-- The remaining mass. -/
def ZT (b : ℝ) (j : ℕ) : ℝ := √(pT b j / b) * BT b j

variable {b : ℝ}

theorem abs_neg_pow_le (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) : |(-b) ^ j| ≤ 1 := by
  rw [abs_pow, abs_neg, abs_of_pos hb]
  exact pow_le_one₀ hb.le (by linarith)

theorem neg_pow_le_half (hb : 0 < b) (hb' : b ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    |(-b) ^ j| ≤ 1 / 2 := by
  rw [abs_pow, abs_neg, abs_of_pos hb]
  calc b ^ j ≤ b ^ 1 := pow_le_pow_of_le_one hb.le (by linarith) hj
    _ ≤ 1 / 2 := by rw [pow_one]; exact hb'

/-- The closed form of the root marginal. -/
theorem pT_eq (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) :
    pT b j = b * (1 - (-b) ^ j) / (1 - b ^ 2 * (-b) ^ j) := by
  induction j with
  | zero => simp [pT]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_neg_pow_le hb hb' j)
    rw [pT, ih, pow_succ (-b) j]
    set z := (-b) ^ j
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
    have hb3 : 0 < b ^ 2 := by positivity
    have e1 : 0 < 1 - b ^ 2 * z := by nlinarith
    have e2 : 0 < 1 + b * z := by nlinarith
    have e3 : 0 < 1 - b ^ 2 * (z * -b) := by nlinarith [mul_pos hb hb3]
    have e4 : 1 - b * (1 - z) / (1 - b ^ 2 * z) = (1 - b) * (1 + b * z) / (1 - b ^ 2 * z) := by
      rw [eq_div_iff e1.ne', sub_mul, div_mul_cancel₀ _ e1.ne']; ring
    have hb4 : 0 < 1 - b := by linarith
    have e5 : 0 < (1 - b) * (1 + b * z) / (1 - b ^ 2 * z) := by positivity
    rw [e4, div_eq_div_iff (by positivity) e3.ne']
    field_simp
    ring

/-- The closed form of the remaining mass. -/
theorem BT_eq (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) :
    (Even j → 0 < j → BT b j = (1 - b ^ 2 * (-b) ^ j) / (1 + b * (-b) ^ j)) ∧
      (Odd j → BT b j = (1 + b * (-b) ^ j) / (1 - (-b) ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
    have hb3 : 0 < b ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨fun h => by simp at h, fun _ => ?_⟩
      have h1 : 1 - -b ≠ 0 := by rw [sub_neg_eq_add]; positivity
      simp only [BT, pT, zero_add, pow_one, zero_mul, add_zero]
      rw [eq_div_iff h1]
      ring
    obtain ⟨h1, h2⟩ := abs_le.1 (neg_pow_le_half hb hb' hj)
    have hp := pT_eq hb hb' j
    rw [BT, hp, pow_succ (-b) j]
    set z := (-b) ^ j
    have e1 : 0 < 1 - b ^ 2 * z := by nlinarith
    have e2 : 0 < 1 + b * z := by nlinarith
    have e3 : 0 < 1 - z := by linarith
    constructor
    · intro he _
      have ho : Odd j := by
        rw [← Nat.not_even_iff_odd]
        intro h; exact (Nat.even_add_one.1 he) h
      rw [ih.2 ho]
      have e4 : 0 < 1 + b * (z * -b) := by nlinarith
      rw [eq_div_iff e4.ne']
      field_simp
      ring
    · intro ho
      have he : Even j := by
        rcases Nat.even_or_odd j with h | h
        · exact h
        · exact absurd (h.add_one) (Nat.not_even_iff_odd.2 ho)
      rw [ih.1 he hj]
      have e4 : 0 < 1 - z * -b := by nlinarith
      rw [eq_div_iff e4.ne']
      field_simp
      ring

theorem pT_nonneg (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) : 0 ≤ pT b j := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_neg_pow_le hb hb' j)
  rw [pT_eq hb hb']
  have : 0 < b ^ 2 := by positivity
  exact div_nonneg (mul_nonneg hb.le (by linarith)) (by nlinarith)

/-- The marginal is at least half of its value on the full tree. -/
theorem half_le_pT (hb : 0 < b) (hb' : b ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) : b / 2 ≤ pT b j := by
  obtain ⟨h1, h2⟩ := abs_le.1 (neg_pow_le_half hb hb' hj)
  rw [pT_eq hb hb']
  set z := (-b) ^ j
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
  have hb3 : 0 < b ^ 2 := by positivity
  have e1 : 0 < 1 - b ^ 2 * z := by nlinarith
  rw [le_div_iff₀ e1]
  have : (1 - b ^ 2 * z) / 2 ≤ 1 - z := by nlinarith
  nlinarith

theorem BT_nonneg (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) : 0 ≤ BT b j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := mul_nonneg (pT_nonneg hb hb' j) ih
    rw [BT]; linarith

theorem ZT_zero : ZT b 0 = 0 := by simp [ZT, BT]

theorem ZT_nonneg (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) : 0 ≤ ZT b j :=
  mul_nonneg (Real.sqrt_nonneg _) (BT_nonneg hb hb' j)

/-- The recursion for the remaining mass: `d - 1 = (1 - b) / b` full children and one child with a
removed subtree. -/
theorem ZT_succ (hb : 0 < b) (hb' : b ≤ 1 / 2) (j : ℕ) :
    (1 - b) / b * √(pT b (j + 1) * b) + √(pT b (j + 1) * pT b j) * ZT b j = ZT b (j + 1) := by
  have h0 := pT_nonneg hb hb' (j + 1)
  have h1 := pT_nonneg hb hb' j
  have e1 : √(pT b (j + 1) * b) = √(pT b (j + 1) / b) * b := by
    rw [show pT b (j + 1) * b = pT b (j + 1) / b * b ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le]
  have e2 : √(pT b (j + 1) * pT b j) * √(pT b j / b) = √(pT b (j + 1) / b) * pT b j := by
    rw [← Real.sqrt_mul (by positivity),
      show pT b (j + 1) * pT b j * (pT b j / b) = pT b (j + 1) / b * pT b j ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h1]
  have e3 : BT b (j + 1) = 1 - b + pT b j * BT b j := rfl
  rw [ZT, ZT, ← mul_assoc, e2, e1, e3]
  field_simp

/-- The loss (8.1) in the form used below. -/
theorem ZT_sq_le (hb : 0 < b) (hb' : b ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    ZT b j ^ 2 ≤ 1 - (1 + b) ^ 2 * b ^ j * (1 - 2 * b ^ j) := by
  have hz : ZT b j ^ 2 = pT b j / b * BT b j ^ 2 := by
    rw [ZT, mul_pow, Real.sq_sqrt (div_nonneg (pT_nonneg hb hb' j) hb.le)]
  have hw0 : 0 < b ^ j := by positivity
  have hw : b ^ j ≤ 1 / 2 := by
    have := neg_pow_le_half hb hb' hj
    rwa [abs_pow, abs_neg, abs_of_pos hb] at this
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
  have hb3 : 0 < b ^ 2 := by positivity
  rw [hz, pT_eq hb hb']
  rcases Nat.even_or_odd j with he | ho
  · rw [(BT_eq hb hb' j).1 he (by omega), he.neg_pow]
    set w := b ^ j
    have e1 : 0 < 1 - b ^ 2 * w := by nlinarith
    have e2 : 0 < 1 + b * w := by positivity
    have e3 : b * (1 - w) / (1 - b ^ 2 * w) / b * ((1 - b ^ 2 * w) / (1 + b * w)) ^ 2 =
        1 - (1 + b) ^ 2 * w * (1 / (1 + b * w) ^ 2) := by
      field_simp
      ring
    rw [e3]
    have e4 : 1 - 2 * w ≤ 1 / (1 + b * w) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : (1 + b * w) ^ 2 ≤ 1 + 2 * w := by
        nlinarith [mul_pos hb hw0, mul_nonneg hb.le (by linarith : 0 ≤ 1 / 2 - w)]
      nlinarith
    have : 0 ≤ (1 + b) ^ 2 * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e4 this]
  · rw [(BT_eq hb hb' j).2 ho, ho.neg_pow]
    set w := b ^ j
    have e1 : 0 < 1 + b ^ 2 * w := by positivity
    have e2 : 0 < 1 + w := by positivity
    have e3 : b * (1 - -w) / (1 - b ^ 2 * -w) / b * ((1 + b * -w) / (1 - -w)) ^ 2 =
        1 - (1 + b) ^ 2 * w * (1 / ((1 + w) * (1 + b ^ 2 * w))) := by
      rw [show 1 - b ^ 2 * -w = 1 + b ^ 2 * w by ring, show 1 - -w = 1 + w by ring,
        show 1 + b * -w = 1 - b * w by ring]
      field_simp
      ring
    rw [e3]
    have e4 : 1 - 2 * w ≤ 1 / ((1 + w) * (1 + b ^ 2 * w)) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : (1 + w) * (1 + b ^ 2 * w) ≤ 1 + 2 * w := by nlinarith [mul_pos hb3 hw0]
      nlinarith
    have : 0 ≤ (1 + b) ^ 2 * w := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e4 this]

end CriticalMixing.HardCoreUpper.Candidates
