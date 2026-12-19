import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two scalar recursions

`sqrt_mul_le_two` solves `D' ≤ D - a D^{3/2}` without any bound on the initial value. It gives
`D ≤ 1/16` after `8/a` steps.
-/

noncomputable section

namespace CriticalMixing

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow]
  rcases hx.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by norm_num)]; simp
  · nth_rewrite 2 [← Real.rpow_one x]
    rw [← Real.rpow_add h]; norm_num

theorem sqrt_step {a D D' : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (h : D' ≤ D - a * (D * √D)) : √D' * (1 + a * √D / 2) ≤ √D := by
  have hs := Real.sqrt_nonneg D
  have e := Real.sq_sqrt hD
  have e' := Real.sq_sqrt hD'
  have hx : 0 ≤ a * √D := mul_nonneg ha hs
  refine abs_le_of_sq_le_sq' ?_ hs |>.2
  rw [mul_pow, e', e]
  set x := a * √D with hxdef
  have h' : D' ≤ D * (1 - x) := by rw [hxdef]; linarith
  calc D' * (1 + x / 2) ^ 2 ≤ D * (1 - x) * (1 + x / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    _ = D - D * (x ^ 2 * (3 + x) / 4) := by ring
    _ ≤ D := by
        have : 0 ≤ D * (x ^ 2 * (3 + x) / 4) := by positivity
        linarith

theorem sqrt_mul_le_two {a : ℝ} (ha : 0 ≤ a) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (h : ∀ k, D (k + 1) ≤ D k - a * (D k * √(D k))) (k : ℕ) : √(D k) * (a * k) ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := sqrt_step ha (hD k) (hD (k + 1)) (h k)
    have h0 := Real.sqrt_nonneg (D k)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hp : 0 < 1 + a * √(D k) / 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ a * ((k : ℝ) + 1))
    push_cast
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith

/-- After `8/a` steps the recursion `D' ≤ D - a D^{3/2}` reaches `1/16` from any start. -/
theorem small_of_rec {a : ℝ} (ha : 0 < a) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (h : ∀ k, D (k + 1) ≤ D k - a * (D k * √(D k))) {k : ℕ} (hk : 8 / a ≤ k) : D k ≤ 1 / 16 := by
  have h1 := sqrt_mul_le_two ha.le hD h k
  have h2 : 8 ≤ a * k := by rwa [div_le_iff₀' ha] at hk
  have h3 : √(D k) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (D k))
    linarith
  have h4 := Real.sq_sqrt (hD k)
  nlinarith [Real.sqrt_nonneg (D k)]

/-- The two phases of the hard-core recursion: geometric decay above `N`, then `D^{3/2}` below. -/
theorem small_of_rec_min {r N : ℝ} (hr : 0 < r) (hN : 1 ≤ N) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (h : ∀ k, D (k + 1) ≤ D k - r * (D k * min 1 √((1 + D k) / N))) {k₁ k₂ : ℕ}
    (h1 : D 0 * Real.exp (-(r * k₁)) ≤ 1) (h2 : 8 * √N / r ≤ k₂) : D (k₁ + k₂) ≤ 1 / 16 := by
  have hN0 : 0 < N := by linarith
  have hanti : ∀ k, D (k + 1) ≤ D k := fun k => by
    have : 0 ≤ r * (D k * min 1 √((1 + D k) / N)) :=
      mul_nonneg hr.le (mul_nonneg (hD k) (le_min zero_le_one (Real.sqrt_nonneg _)))
    linarith [h k]
  have hphase : ∀ k : ℕ, D k ≤ N ∨ D k ≤ D 0 * Real.exp (-(r * k)) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hk : D k ≤ N
      · exact Or.inl ((hanti k).trans hk)
      · right
        have hk' := ih.resolve_left hk
        push Not at hk
        have hm : min 1 √((1 + D k) / N) = 1 := by
          refine min_eq_left (Real.one_le_sqrt.2 ?_)
          rw [one_le_div hN0]; linarith
        have h3 := h k
        rw [hm, mul_one] at h3
        have h4 := Real.add_one_le_exp (-r)
        have e : -(r * ((k + 1 : ℕ) : ℝ)) = -(r * k) + -r := by push_cast; ring
        rw [e, Real.exp_add]
        calc D (k + 1) ≤ D k * (-r + 1) := by linarith
          _ ≤ D k * Real.exp (-r) := mul_le_mul_of_nonneg_left h4 (hD k)
          _ ≤ D 0 * Real.exp (-(r * k)) * Real.exp (-r) :=
            mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le
          _ = _ := by ring
  have hstart : D k₁ ≤ N := (hphase k₁).elim id fun h' => h'.trans (h1.trans hN)
  have hle : ∀ j, D (k₁ + j) ≤ N := by
    intro j
    induction j with
    | zero => exact hstart
    | succ j ih => exact (hanti _).trans ih
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  refine small_of_rec (a := r / √N) (div_pos hr hsN) (D := fun j => D (k₁ + j))
    (fun j => hD _) (fun j => ?_) ?_
  · have h3 := h (k₁ + j)
    have h4 : √(D (k₁ + j)) / √N ≤ min 1 √((1 + D (k₁ + j)) / N) := by
      rw [← Real.sqrt_div (hD _)]
      refine le_min ?_ (Real.sqrt_le_sqrt ?_)
      · exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow, div_le_one hN0]; exact hle j⟩
      · exact div_le_div_of_nonneg_right (by linarith) hN0.le
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (hD (k₁ + j))) hr.le
    have e : r / √N * (D (k₁ + j) * √(D (k₁ + j))) = r * (D (k₁ + j) * (√(D (k₁ + j)) / √N)) := by
      ring
    rw [e]
    exact h3.trans (by linarith)
  · rw [div_div_eq_mul_div]; exact h2

end CriticalMixing
