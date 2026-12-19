import CriticalMixing.HardCore.Upper.Candidates.Tree
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar facts on the recursion at criticality

The fixed point `1 / d`, the bound `qMax d ≤ 81 / d`, and the passage from messages to marginals.
-/

noncomputable section

open Finset

namespace CriticalMixing.HardCoreUpper.Candidates

variable {d : ℕ}

theorem lamC_pos (hd : 2 ≤ d) : 0 < lamC d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold lamC
  positivity

theorem lamC_mul_pow (hd : 2 ≤ d) : lamC d * (1 - 1 / d) ^ d = 1 / ((d : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < d := by linarith
  rw [show (1 : ℝ) - 1 / d = (d - 1) / d by field_simp, div_pow, lamC, pow_succ]
  field_simp

theorem lamC_le (hd : 2 ≤ d) : Real.exp 1 * lamC d ≤ 81 / d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < d := by linarith
  have e1 : lamC d * d = (1 + 1 / ((d : ℝ) - 1)) ^ (d + 1) := by
    rw [show (1 : ℝ) + 1 / (d - 1) = d / (d - 1) by field_simp; ring, div_pow, lamC, pow_succ,
      pow_succ]
    field_simp
  have e2 : (1 + 1 / ((d : ℝ) - 1)) ^ (d + 1) ≤ Real.exp 1 ^ 3 := by
    calc (1 + 1 / ((d : ℝ) - 1)) ^ (d + 1) ≤ Real.exp (1 / ((d : ℝ) - 1)) ^ (d + 1) := by
          gcongr
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (1 / ((d : ℝ) - 1))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (((3 : ℕ) : ℝ) * 1) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          rw [mul_one_div, div_le_iff₀ h1]
          linarith
      _ = Real.exp 1 ^ 3 := Real.exp_natCast_mul _ _
  have e3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  rw [le_div_iff₀ h2, mul_assoc, e1]
  calc Real.exp 1 * (1 + 1 / ((d : ℝ) - 1)) ^ (d + 1) ≤ Real.exp 1 * Real.exp 1 ^ 3 := by gcongr
    _ ≤ 3 * 3 ^ 3 := by gcongr
    _ = 81 := by norm_num

theorem qMax_nonneg (hd : 2 ≤ d) : 0 ≤ qMax d := by
  have := lamC_pos hd
  unfold qMax
  positivity

theorem qMax_lt_one (hd : 2 ≤ d) : qMax d < 1 := by
  have := lamC_pos hd
  unfold qMax
  rw [div_lt_one (by positivity)]
  linarith

theorem qMax_le (hd : 2 ≤ d) : qMax d ≤ 81 / d := by
  have := lamC_pos hd
  refine le_trans ?_ (lamC_le hd)
  unfold qMax
  refine div_le_self (by positivity) ?_
  have : 0 < Real.exp 1 * lamC d := by positivity
  linarith

section Par

variable {ι : Type} {s : Finset ι} {l : ℝ} {q : ι → ℝ}

theorem par_nonneg (hl : 0 ≤ l) (hq : ∀ i ∈ s, q i ≤ 1) : 0 ≤ par l s q := by
  have : 0 ≤ ∏ i ∈ s, (1 - q i) := Finset.prod_nonneg fun i hi => by linarith [hq i hi]
  unfold par
  positivity

theorem par_le_qMax (hd : 2 ≤ d) (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) : par l s q ≤ qMax d := by
  have h0 : 0 ≤ ∏ i ∈ s, (1 - q i) := Finset.prod_nonneg fun i hi => by linarith [(hq i hi).2]
  have h1 : ∏ i ∈ s, (1 - q i) ≤ 1 := Finset.prod_le_one₀ (fun i hi => by linarith [(hq i hi).2])
    fun i hi => by linarith [(hq i hi).1]
  have h2 : l * ∏ i ∈ s, (1 - q i) ≤ Real.exp 1 * lamC d := by
    calc l * ∏ i ∈ s, (1 - q i) ≤ lamC d * 1 := by gcongr; exact (lamC_pos hd).le
      _ ≤ Real.exp 1 * lamC d := by
        rw [mul_one]
        exact le_mul_of_one_le_left (lamC_pos hd).le (Real.one_le_exp zero_le_one)
  have h3 : 0 ≤ l * ∏ i ∈ s, (1 - q i) := mul_nonneg hl h0
  unfold par qMax
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- Dead neighbours contribute the factor one. -/
theorem par_subset {s' : Finset ι} (hs : s' ⊆ s) (hq : ∀ i ∈ s, i ∉ s' → q i = 0) :
    par l s q = par l s' q := by
  unfold par
  rw [Finset.prod_subset hs fun i hi hi' => by rw [hq i hi hi', sub_zero]]

theorem par_zero : par 0 s q = 0 := by simp [par]

/-- The fixed point of the recursion with `d` children. -/
theorem par_fixed (hd : 2 ≤ d) (hs : s.card = d) (hq : ∀ i ∈ s, q i = 1 / d) :
    par (lamC d) s q = 1 / d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < d := by linarith
  unfold par
  rw [Finset.prod_congr rfl fun i hi => by rw [hq i hi], Finset.prod_const, hs, lamC_mul_pow hd]
  field_simp
  ring

/-- The root with `d + 1` children. -/
theorem par_top (hd : 2 ≤ d) (hs : s.card = d + 1) (hq : ∀ i ∈ s, q i = 1 / d) :
    par (lamC d) s q = 1 / (d + 1) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < d := by linarith
  unfold par
  rw [Finset.prod_congr rfl fun i hi => by rw [hq i hi], Finset.prod_const, hs, pow_succ,
    ← mul_assoc, lamC_mul_pow hd]
  field_simp

/-- A node whose child `i` has lost a subtree. -/
theorem par_step [DecidableEq ι] (hd : 2 ≤ d) (hs : s.card = d) {i : ι} (hi : i ∈ s) {j : ℕ}
    (hqi : q i = pT (1 / d) j) (hq : ∀ k ∈ s, k ≠ i → q k = 1 / d) :
    par (lamC d) s q = pT (1 / d) (j + 1) := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < d := by linarith
  have h3 : (1 - 1 / (d : ℝ)) ≠ 0 := by
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one h2]; linarith
    linarith
  have e1 : ∏ k ∈ s, (1 - q k) = (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - pT (1 / d) j) := by
    rw [← Finset.mul_prod_erase _ _ hi, hqi, mul_comm,
      Finset.prod_congr rfl fun k hk => by
        rw [hq k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)],
      Finset.prod_const, Finset.card_erase_of_mem hi, hs]
  have e2 : lamC d * (1 - 1 / (d : ℝ)) ^ (d - 1) = 1 / d / (1 - 1 / d) ^ 2 := by
    have h4 := lamC_mul_pow hd
    have h5 : (1 - 1 / (d : ℝ)) ^ d = (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - 1 / d) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h5, ← mul_assoc] at h4
    rw [eq_div_iff (by positivity), sq, ← mul_assoc, h4]
    field_simp
  unfold par
  rw [e1, ← mul_assoc, e2, pT]
  set p := pT (1 / (d : ℝ)) j
  set c := 1 / (d : ℝ)
  have h6 : (1 - c) ^ 2 ≠ 0 := pow_ne_zero _ h3
  rw [show c / (1 - c) ^ 2 * (1 - p) = c * (1 - p) / (1 - c) ^ 2 by ring,
    show 1 + c * (1 - p) / (1 - c) ^ 2 = ((1 - c) ^ 2 + c * (1 - p)) / (1 - c) ^ 2 by
      field_simp, div_div_div_cancel_right₀ h6]

end Par

/-! ## Messages and marginals -/

theorem sub_le_two_artanh {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    x - y ≤ 2 * (Real.artanh x - Real.artanh y) := by
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
    Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have h1 : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h3
  have h4 : x - y ≤ 1 - ((1 + x) / (1 - x) / ((1 + y) / (1 - y)))⁻¹ := by
    have e : 1 - ((1 + x) / (1 - x) / ((1 + y) / (1 - y)))⁻¹ =
        2 * (x - y) / ((1 + x) * (1 - y)) := by
      have a1 : 1 - x ≠ 0 := by linarith
      have a2 : 1 - y ≠ 0 := by linarith
      have a3 : 1 + x ≠ 0 := by linarith
      have a4 : 1 + y ≠ 0 := by linarith
      field_simp
      ring
    rw [e, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    have h5 : (1 + x) * (1 - y) ≤ 2 := by nlinarith
    nlinarith
  linarith

/-- A change of the scaled message changes the marginal by `O(1 / d)` times as much. -/
theorem abs_sub_le_msg (hd : 2 ≤ d) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ qMax d) (hq : 0 ≤ q)
    (hq' : q ≤ qMax d) : |p - q| ≤ 36 / d * |msg d p - msg d q| := by
  wlog hqp : q ≤ p generalizing p q
  · rw [abs_sub_comm p, abs_sub_comm (msg d p)]
    exact this hq hq' hp hp' (not_le.1 hqp).le
  have h2 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                              linarith
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 h2
  have hxy : √q ≤ √p := Real.sqrt_le_sqrt hqp
  have hx1 : √p < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [qMax_lt_one hd]
  have hx2 : √p ≤ 9 / √(d : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt h2.le]
    refine hp'.trans ((qMax_le hd).trans (by norm_num))
  have h3 := sub_le_two_artanh (Real.sqrt_nonneg q) hxy hx1
  have h4 : 0 ≤ √p - √q := by linarith
  have e1 : p - q = (√p - √q) * (√p + √q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have e2 : msg d p - msg d q = √(d : ℝ) * (Real.artanh √p - Real.artanh √q) := by
    unfold msg; ring
  have h5 : 0 ≤ Real.artanh √p - Real.artanh √q := by linarith
  rw [abs_of_nonneg (by linarith), e2, abs_of_nonneg (by positivity), e1]
  calc (√p - √q) * (√p + √q)
      ≤ (2 * (Real.artanh √p - Real.artanh √q)) * (9 / √(d : ℝ) + 9 / √(d : ℝ)) := by
        have := Real.sqrt_nonneg q
        gcongr
        linarith
    _ = 36 / √(d : ℝ) * (Real.artanh √p - Real.artanh √q) := by ring
    _ = 36 / d * (√(d : ℝ) * (Real.artanh √p - Real.artanh √q)) := by
        have : (d : ℝ) = √(d : ℝ) * √(d : ℝ) := (Real.mul_self_sqrt h2.le).symm
        rw [← mul_assoc]
        congr 1
        rw [div_mul_eq_mul_div, div_eq_div_iff hs.ne' h2.ne']
        nth_rewrite 1 [this]
        ring

end CriticalMixing.HardCoreUpper.Candidates
