import CriticalMixing.Entropy.Combine
import CriticalMixing.Entropy.SpinLinear

/-!
# The entropy bound down to zero entropy

Combine the estimates for large and small entropy before taking the minimum
of the two absolute constants for the signs of the interaction.
-/

noncomputable section
open scoped Classical
namespace CriticalMixing

namespace IsingUpper

def StrongSpinEntropy [Interaction] (c : ℝ) : Prop :=
  ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
    ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      let H := kl ν (isingLaw Δ G)
      c * H * min 1 √((1 + H) / n) ≤ diss (isingWeight (signedBeta Δ) G) ν

theorem spin_strong [Interaction] :
    ∃ c : ℝ, 0 < c ∧ StrongSpinEntropy c := by
  obtain ⟨a, ha, h⟩ := spin_linear
  obtain ⟨b, hb, k⟩ := signedDissipation
  refine ⟨min a b / 2, by positivity, fun n Δ hΔ hn G hG ν hν => ?_⟩
  have hn' : 0 < n := by omega
  let H := kl ν (isingLaw Δ G)
  have hH : 0 ≤ H := kl_nonneg' hν (gibbs_ising_isLaw _ G)
    fun x hx => absurd hx (gibbs_ising_pos _ G x).ne'
  refine combine_dissipation ha hb hH (by positivity) (h n Δ hΔ hn G hG ν hν) ?_
  have he : H ^ (3/2 : ℝ) = H * √H := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hH (by norm_num)]
    norm_num
  calc b * H * min 1 √(H / n)
      ≤ b * H * √(H / n) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = b * H ^ (3/2 : ℝ) / √(n : ℝ) := by rw [he, Real.sqrt_div hH]; ring
    _ ≤ _ := k n Δ hΔ hn G hG ν hν

theorem StrongSpinEntropy.mono [Interaction] {a b : ℝ} (h : StrongSpinEntropy a)
    (hab : b ≤ a) : StrongSpinEntropy b := by
  intro n Δ hΔ hn G hG ν hν
  have hH : 0 ≤ kl ν (isingLaw Δ G) := kl_nonneg' hν (gibbs_ising_isLaw _ G)
    fun x hx => absurd hx (gibbs_ising_pos _ G x).ne'
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hH)
    (le_min zero_le_one (Real.sqrt_nonneg _))).trans (h n Δ hΔ hn G hG ν hν)

end IsingUpper

open IsingUpper

/-- One entropy constant for both signs, all graph sizes, and every input law. -/
theorem isingEntropy :
    ∃ c : ℝ, 0 < c ∧ @StrongSpinEntropy ⟨false⟩ c ∧ @StrongSpinEntropy ⟨true⟩ c := by
  obtain ⟨a, ha, h⟩ := @spin_strong ⟨false⟩
  obtain ⟨b, hb, k⟩ := @spin_strong ⟨true⟩
  exact ⟨min a b, lt_min ha hb, @StrongSpinEntropy.mono ⟨false⟩ _ _ h (min_le_left _ _),
    @StrongSpinEntropy.mono ⟨true⟩ _ _ k (min_le_right _ _)⟩

end CriticalMixing
