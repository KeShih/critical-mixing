import CriticalMixing.HardCore.Upper.Rounds.Coins
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Revealing a random set one site at a time

`avg s U φ` is a polynomial in the density `s`. Its derivative is the mean of the changes of `φ` when
one more site is added, divided by `1 - s`. Integrating from `0` to `θ` gives nonnegative weights `κ B`
of total mass at most `2 θ` with

`φ ∅ - avg θ U φ = ∑ B, κ B * ∑ j ∈ U \ B, (φ B - φ (insert j B))`.

The weights do not depend on `φ`. This replaces the exponential reveal times of the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

theorem avg_zero_density (U : Finset V) (φ : Finset V → ℝ) : avg 0 U φ = φ ∅ := by
  induction U using Finset.induction_on generalizing φ with
  | empty => rw [avg_empty]
  | insert z U hz ih => rw [avg_insert hz, ih]; ring

/-- The derivative in the density. -/
theorem hasDerivAt_avg (U : Finset V) (φ : Finset V → ℝ) {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt (fun x => avg x U φ)
      (avg s U (fun B => ∑ j ∈ U \ B, (φ (insert j B) - φ B)) / (1 - s)) s := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
  induction U using Finset.induction_on generalizing φ with
  | empty => simpa [avg_empty] using hasDerivAt_const s (φ ∅)
  | insert z U hz ih =>
    have e : (fun x => avg x (insert z U) φ) =
        fun x => x * avg x U (fun B => φ (insert z B)) + (1 - x) * avg x U φ := by
      funext x
      rw [avg_insert hz, avg_add, avg_mul, avg_mul]
    rw [e]
    refine (((hasDerivAt_id s).mul (ih fun B => φ (insert z B))).add
      (((hasDerivAt_id s).const_sub 1).mul (ih φ))).congr_deriv ?_
    rw [avg_insert hz]
    have e2 : avg s U (fun B =>
        s * ∑ j ∈ insert z U \ insert z B, (φ (insert j (insert z B)) - φ (insert z B)) +
          (1 - s) * ∑ j ∈ insert z U \ B, (φ (insert j B) - φ B)) =
        avg s U (fun B =>
          s * ∑ j ∈ U \ B, (φ (insert z (insert j B)) - φ (insert z B)) +
          ((1 - s) * ∑ j ∈ U \ B, (φ (insert j B) - φ B) +
            ((1 - s) * φ (insert z B) + -(1 - s) * φ B))) := by
      refine avg_congr fun B hB => ?_
      have hzB : z ∉ B := fun h => hz (hB h)
      have s1 : insert z U \ insert z B = U \ B := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h2, h3⟩
          · exact absurd h h2
          · exact ⟨h, h3⟩
        · rintro ⟨h, h3⟩
          exact ⟨Or.inr h, fun h4 => hz (h4 ▸ h), h3⟩
      have s2 : insert z U \ B = insert z (U \ B) := Finset.insert_sdiff_of_notMem U hzB
      have hz' : z ∉ U \ B := fun h => hz (Finset.mem_sdiff.1 h).1
      rw [s1, s2, Finset.sum_insert hz']
      simp only [Finset.insert_comm _ z B]
      ring
    rw [e2]
    simp only [avg_add, avg_mul, id]
    field_simp
    ring

theorem continuous_bern (U B : Finset V) : Continuous fun s : ℝ => bern s U B := by
  unfold bern
  refine continuous_finsetProd _ fun v _ => ?_
  split_ifs
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- **The interpolation weights.** -/
theorem reveal_weights (U : Finset V) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    ∃ κ : Finset V → ℝ, (∀ B, 0 ≤ κ B) ∧ ∑ B ∈ U.powerset, κ B ≤ 2 * θ ∧
      ∀ φ : Finset V → ℝ, φ ∅ - avg θ U φ =
        ∑ B ∈ U.powerset, κ B * ∑ j ∈ U \ B, (φ B - φ (insert j B)) := by
  have hI : ∀ s ∈ Set.uIcc 0 θ, 0 ≤ s ∧ s ≤ 1 / 2 := by
    intro s hs
    rw [Set.uIcc_of_le h0] at hs
    exact ⟨hs.1, hs.2.trans h1⟩
  have hc : ∀ B, ContinuousOn (fun s : ℝ => bern s U B / (1 - s)) (Set.uIcc 0 θ) := fun B =>
    (continuous_bern U B).continuousOn.div (continuous_const.sub continuous_id).continuousOn
      fun s hs => by have := (hI s hs).2; change 1 - s ≠ 0; linarith
  have hint : ∀ B, IntervalIntegrable (fun s : ℝ => bern s U B / (1 - s)) MeasureTheory.volume 0 θ :=
    fun B => (hc B).intervalIntegrable
  refine ⟨fun B => ∫ s in (0 : ℝ)..θ, bern s U B / (1 - s), fun B => ?_, ?_, fun φ => ?_⟩
  · refine intervalIntegral.integral_nonneg h0 fun s hs => ?_
    have := hI s (by rwa [Set.uIcc_of_le h0])
    exact div_nonneg (bern_nn this.1 (by linarith) U B) (by linarith)
  · rw [← intervalIntegral.integral_finsetSum fun B _ => hint B]
    have hle : ∫ s in (0 : ℝ)..θ, ∑ B ∈ U.powerset, bern s U B / (1 - s) ≤
        ∫ _ in (0 : ℝ)..θ, (2 : ℝ) := by
      refine intervalIntegral.integral_mono_on h0 ?_ (by simp) fun s hs => ?_
      · exact (continuousOn_finsetSum _ fun B _ => hc B).intervalIntegrable
      · have hs' := hI s (by rwa [Set.uIcc_of_le h0])
        rw [← Finset.sum_div, div_le_iff₀ (by linarith)]
        have := avg_const s 1 U
        simp only [avg, mul_one] at this
        rw [this]; linarith
    refine hle.trans (le_of_eq ?_)
    simp; ring
  · have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
      (f := fun x => avg x U φ)
      (f' := fun s => avg s U (fun B => ∑ j ∈ U \ B, (φ (insert j B) - φ B)) / (1 - s))
      (fun s hs => hasDerivAt_avg U φ (by have := (hI s hs).2; intro h; linarith)) ?_
    swap
    · refine ContinuousOn.intervalIntegrable ?_
      have e : (fun s => avg s U (fun B => ∑ j ∈ U \ B, (φ (insert j B) - φ B)) / (1 - s)) =
          fun s => ∑ B ∈ U.powerset, bern s U B / (1 - s) *
            ∑ j ∈ U \ B, (φ (insert j B) - φ B) := by
        funext s
        rw [avg, Finset.sum_div]
        exact Finset.sum_congr rfl fun B _ => by ring
      rw [e]
      exact continuousOn_finsetSum _ fun B _ => (hc B).mul continuousOn_const
    rw [avg_zero_density] at hd
    have e : ∀ s : ℝ, avg s U (fun B => ∑ j ∈ U \ B, (φ (insert j B) - φ B)) / (1 - s) =
        ∑ B ∈ U.powerset, bern s U B / (1 - s) * ∑ j ∈ U \ B, (φ (insert j B) - φ B) := by
      intro s
      rw [avg, Finset.sum_div]
      exact Finset.sum_congr rfl fun B _ => by ring
    simp only [e] at hd
    rw [intervalIntegral.integral_finsetSum fun B _ => (hint B).mul_const _] at hd
    simp only [intervalIntegral.integral_mul_const] at hd
    have e3 : φ ∅ - avg θ U φ = -(avg θ U φ - φ ∅) := by ring
    rw [e3, ← hd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

end CriticalMixing.HardCoreUpper.Rounds
