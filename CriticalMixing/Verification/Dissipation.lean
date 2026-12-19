import CriticalMixing.Entropy.Ising
import CriticalMixing.Entropy.HardCore
import CriticalMixing.Verification.Conditional
import CriticalMixing.Verification.Activities
import CriticalMixing.Verification.Signs

/-! # One entropy bound in conditional probabilities for all three models -/

noncomputable section
open CriticalMixing CriticalMixing.IsingUpper CriticalMixing.HardCoreUpper
open scoped Classical
namespace MixingAudit

variable {n Δ : ℕ} {w w' : State n → ℝ} {c N : ℝ}

lemma conditional_dissipation (ν w : State n → ℝ) :
    (∑ i : Fin n, ∑ x, ν x * Real.log (conditionalBit ν i x / conditionalBit w i x)) =
      diss w ν := by
  unfold diss siteEnt kl upd conditionalBit
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool, div_div]

lemma entropy_of_dissipation
    (h : ∀ ν : State n → ℝ, IsLaw ν → (∀ x, w x = 0 → ν x = 0) →
      c * kl ν (gibbs w) * min 1 √((1 + kl ν (gibbs w)) / N) ≤ diss w ν) :
    EntropyBound c N w := by
  intro ν hν hsupp hzero
  rw [conditional_dissipation]
  exact h ν ⟨hν, hsupp⟩ hzero

lemma EntropyBound.scale {a : ℝ} (h : EntropyBound c N w) (ha : 0 < a)
    (hw : ∀ x, w' x = a * w x) : EntropyBound c N w' := by
  have hs : stationary w' = stationary w := by
    funext x
    simp only [stationary, hw, ← Finset.mul_sum, mul_div_mul_left _ _ ha.ne']
  have he : conditionalBit w' = conditionalBit w := by
    funext i x
    simp only [conditionalBit, hw, ← mul_add, mul_div_mul_left _ _ ha.ne']
  intro ν hν ht hz
  rw [hs, he]
  exact h ν hν ht (fun x hx => hz x (by rw [hw, hx, mul_zero]))

lemma spin_bound [Interaction] (h : StrongSpinEntropy c) (hΔ : 3 ≤ Δ) (hn : Δ < n)
    (G : Graph n) (hG : G.maxDegree ≤ Δ) :
    EntropyBound c n (isingPoly (Real.exp (2 * signedBeta Δ)) G) := by
  have hh : EntropyBound c n (isingWeight (signedBeta Δ) G) :=
    entropy_of_dissipation fun ν hv _ => h n Δ hΔ hn G hG ν hv
  exact hh.scale (Real.exp_pos _) (Ising.poly_eq _ G)

/-- A single constant applies to all sites, input laws, sizes, degrees and signs. -/
theorem criticalEntropy : CommonEntropy := by
  obtain ⟨a, ha, hF, hA⟩ := isingEntropy
  obtain ⟨b, hb, hB⟩ := hardCoreEntropy
  let c := min a b
  have h₁ := @StrongSpinEntropy.mono ⟨false⟩ _ c hF (min_le_left _ _)
  have h₂ := @StrongSpinEntropy.mono ⟨true⟩ _ c hA (min_le_left _ _)
  have h₃ := hB.mono (min_le_right a b)
  refine ⟨c, lt_min ha hb, fun n Δ hΔ hn G hG => ⟨?_, ?_, ?_⟩⟩
  · rw [ferro_eq, Ising.ferro_eq hΔ]
    simpa only [signedBeta, signJ, Bool.false_eq_true, ite_false, one_mul] using
      @spin_bound n Δ c ⟨false⟩ h₁ hΔ hn G hG
  · rw [anti_eq, Ising.anti_eq hΔ]
    simpa only [signedBeta, signJ, ite_true, neg_one_mul] using
      @spin_bound n Δ c ⟨true⟩ h₂ hΔ hn G hG
  intro ℓ hℓ
  rw [vector_eq]
  refine entropy_of_dissipation fun ν hν hνs => ?_
  have hS : Sys G (Δ - 1) ℓ 1 := by
    refine ⟨by omega, fun v => ?_, fun v => (hℓ v).1, fun v => ?_⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact (G.degree_le_maxDegree v).trans hG
    · rw [one_mul, ← lambdaC_succ, Nat.sub_add_cancel (by omega)]
      exact (hℓ v).2
  simpa only [NN, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one,
    HardCoreUpper.hc] using h₃ (Fin n) G (Δ - 1) ℓ ν hS ⟨hν, hνs⟩

end MixingAudit
