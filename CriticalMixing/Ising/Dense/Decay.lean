import CriticalMixing.Core.Recursion
import Mathlib.Tactic.FieldSimp

/-!
# Two stages of entropy decay

The critical estimate first reduces the entropy to the square of the scale
parameter. Linear decay is needed only below that level.
-/

noncomputable section

namespace CriticalMixing.IsingDense

theorem geometric {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) {r : ℝ}
    (h : ∀ k, D (k + 1) ≤ D k - r * D k) (k j : ℕ) :
    D (k + j) ≤ D k * Real.exp (-(r * j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc]
    calc D (k + j + 1) ≤ D (k + j) * (1 + -r) := by linarith [h (k + j)]
      _ ≤ D (k + j) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-r)]) (hD _)
      _ ≤ D k * Real.exp (-(r * j)) * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]; congr 2; ring

theorem two_stage {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) {a r x : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hx : 1 ≤ x)
    (hc : ∀ k, D (k + 1) ≤ D k - a * (D k * √(D k)))
    (hl : ∀ k, D (k + 1) ≤ D k - r * D k)
    {k j : ℕ} (hk : 8 / (a * x) ≤ k) (hj : 2 * Real.log x / r ≤ j) :
    D (k + j) ≤ 1 / 16 := by
  have hx0 : 0 < x := by linarith
  have hk' : 8 ≤ (a * k) * x := by rw [div_le_iff₀ (by positivity)] at hk; linarith
  have h0 := sqrt_mul_le_two ha.le hD hc k
  have h1 : √(D k) ≤ x / 4 := by
    have h2 := mul_le_mul_of_nonneg_left hk' (Real.sqrt_nonneg (D k))
    have h3 := mul_le_mul_of_nonneg_right h0 hx0.le
    linarith
  have h2 : D k ≤ x ^ 2 / 16 := by
    rw [Real.sqrt_le_left (by positivity)] at h1
    linarith
  rw [div_le_iff₀ hr] at hj
  have he : Real.exp (-(r * j)) ≤ (x ^ 2)⁻¹ := by
    calc _ ≤ Real.exp (-(2 * Real.log x)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hx0, sq]
  refine (geometric hD hl k j).trans ((mul_le_mul h2 he (Real.exp_pos _).le (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

theorem stage_times {n u v r x : ℝ} (hn : 1 ≤ n) (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (hr1 : r ≤ 1) (hx : 1 ≤ x) :
    ∃ k j : ℕ, 8 / ((u / (n * √n)) * (r * √n)) ≤ k ∧
      2 * Real.log x / (v * r / n) ≤ j ∧
      ((k + j : ℕ) : ℝ) ≤ (8 / u + 2 / v + 2) * (n / r * (1 + Real.log x)) := by
  have hn0 : 0 < n := by linarith
  have hlog := Real.log_nonneg hx
  have hn1 : 1 ≤ n / r := (one_le_div hr).2 (by linarith)
  let a := 8 / u * (n / r)
  let b := 2 / v * (n / r) * Real.log x
  refine ⟨⌈a⌉₊, ⌈b⌉₊, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (Nat.le_ceil a)
    unfold a
    field_simp
  · refine le_trans (le_of_eq ?_) (Nat.le_ceil b)
    unfold b
    field_simp
  · have ha := Nat.ceil_lt_add_one (show 0 ≤ a by unfold a; positivity)
    have hb := Nat.ceil_lt_add_one (show 0 ≤ b by unfold b; positivity)
    rw [Nat.cast_add]
    have h1 : 0 ≤ 8 / u * (n / r) * Real.log x := by positivity
    have h2 : 0 ≤ 2 / v * (n / r) := by positivity
    have h3 : 0 ≤ n / r * Real.log x := by positivity
    unfold a at ha
    unfold b at hb
    linarith

end CriticalMixing.IsingDense
