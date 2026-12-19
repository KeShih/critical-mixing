import CriticalMixing.HardCore.Upper.Recursion.Weitz

/-!
# Comparison of a marginal with its activity

`marginalBounds : MarginalBounds` is (4.3). The lower bound uses `(1 + e λ_c)^{-Δ}` for the vacancy
product.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

/-- The vacancy product on at most `n` slots is at least `exp (-n e λ_c)`. -/
theorem exp_le_pow_qMax {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Real.exp (-(n * (Real.exp 1 * lamC d))) ≤ (1 - qMax d) ^ n := by
  have h0 := exp_lamC_pos hd
  have h : Real.exp (-(Real.exp 1 * lamC d)) ≤ 1 - qMax d := by
    rw [one_sub_qMax_eq hd, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith)
      (by linarith [Real.add_one_le_exp (Real.exp 1 * lamC d)])
  calc _ = Real.exp (-(Real.exp 1 * lamC d)) ^ n := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h n

theorem pow_qMax_le_vac {ι : Type} {d : ℕ} (hd : 2 ≤ d) {s : Finset ι} {q : ι → ℝ} {n : ℕ}
    (hs : s.card ≤ n) (h : ∀ i ∈ s, q i ≤ qMax d) : (1 - qMax d) ^ n ≤ ∏ i ∈ s, (1 - q i) := by
  have h0 := one_sub_qMax hd
  have h1 := qMax_nonneg hd
  calc (1 - qMax d) ^ n ≤ (1 - qMax d) ^ s.card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hs
    _ = ∏ _i ∈ s, (1 - qMax d) := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i hi => by linarith [h i hi]

/-- The comparisons (4.3). -/
theorem _root_.CriticalMixing.HardCoreUpper.marginalBounds : MarginalBounds := by
  refine ⟨Real.exp (-54) / 18, 36, by positivity, by norm_num, ?_⟩
  intro V _ _ G d ℓ hS v
  have hd := hS.two_le
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hq1 : ∀ Q, pr G ℓ Q ≤ qMax d := pr_le_qMax hS.nonneg hS.le
  have hq0 : ∀ Q, 0 ≤ pr G ℓ Q := pr_nonneg G hS.nonneg
  have hm := qMax_lt_one hd
  have hrec := weitzRecursion V G ℓ hS.nonneg (Fintype.equivFin V) (∅, v)
  have hpq := hq1 (∅, v)
  rw [pr_empty] at hrec hpq
  simp only [cut_empty] at hrec
  set q : V → ℝ := fun u => pr G ℓ (child G (Fintype.equivFin V) (∅, v) u)
  have hr : ∀ i ∈ G.neighborFinset v, 0 ≤ q i ∧ q i ≤ 1 :=
    fun i _ => ⟨hq0 _, (hq1 _).trans hm.le⟩
  have hl := hS.nonneg v
  have hl' := hS.le v
  have hexp : Real.exp (-54) ≤ ∏ u ∈ G.neighborFinset v, (1 - q u) := by
    refine le_trans ?_ (pow_qMax_le_vac hd (n := d + 1) ?_ fun i _ => hq1 _)
    · refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_pow_qMax hd (d + 1))
      have h1 := mul_exp_lamC_le hd
      have h2 := exp_lamC_pos hd
      have h3 := two_le_cast hd
      push_cast
      nlinarith
    · rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hS.degree_le v
  have hP1 := vac_le_one hr
  refine ⟨?_, ?_, hpq, ?_, ?_⟩
  · rw [hrec, par, le_div_iff₀ (by nlinarith [Real.exp_pos (-54)])]
    set P := ∏ u ∈ G.neighborFinset v, (1 - q u)
    have h17 := hl'.trans (exp_lamC_le hd)
    have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans hexp
    have h1 : 1 + ℓ v * P ≤ 18 := by nlinarith
    calc Real.exp (-54) / 18 * ℓ v * (1 + ℓ v * P) ≤ Real.exp (-54) / 18 * ℓ v * 18 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ℓ v * Real.exp (-54) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hl
  · rw [hrec]
    exact par_le_self hl hr
  · rw [le_div_iff₀ hd0, mul_comm]
    exact mul_le_of_le_qMax hd hpq
  · have h1 := one_sub_qMax hd
    have h2 : Real.exp (-54) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith

end CriticalMixing.HardCoreUpper.Recursion
