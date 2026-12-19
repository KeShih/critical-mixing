import CriticalMixing.Ising.Upper.Basic
import CriticalMixing.Ising.Upper.BinaryEntropy
import CriticalMixing.Ising.Upper.Bernoulli

/-!
# The chain rule for the pinned entropy

`condEnt ν μ S` is the expected divergence `R(S)` between the conditional laws given the spins on `S`.
Pinning one more site `i` lowers it by the expected divergence of the spin at `i`, and this gives the
derivative formula (2.3) for `H(ρ) = pinEnt ν μ ρ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V] {ν μ : (V → Bool) → ℝ} {S : Finset V}

/-- The expected divergence `R(S)` of the conditional laws given `X_S`, where `X_S` has law `ν_S`. -/
def condEnt (ν μ : (V → Bool) → ℝ) (S : Finset V) : ℝ :=
  ∑ τ, ν τ * kl (pinned S ν τ) (pinned S μ τ)

theorem pinEnt_eq (ν μ : (V → Bool) → ℝ) (ρ : ℝ) :
    pinEnt ν μ ρ = ∑ S, bern ρ S * condEnt ν μ S := rfl

/-- Sampling `τ` from `ν` and then `σ` from `ν(· | X_S = τ_S)` gives `σ` the law `ν`. -/
theorem tower (hν : ∀ σ, 0 ≤ ν σ) (S : Finset V) (F : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ σ τ, Agree S σ τ → F σ τ = F σ σ) :
    ∑ τ, ν τ * ∑ σ, pinned S ν τ σ * F σ τ = ∑ σ, ν σ * F σ σ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ τ, ν τ * (pinned S ν τ σ * F σ τ) =
      (if Agree S τ σ then ν τ else 0) * (ν σ / margin S ν σ * F σ σ) := by
    intro τ
    unfold pinned
    by_cases h : Agree S σ τ
    · rw [ite_eq_left h, ite_eq_left h.symm, hF σ τ h, margin_congr h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; simp
  simp_rw [h1]
  rw [← Finset.sum_mul]
  change margin S ν σ * _ = _
  rcases (hν σ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have := margin_pos (S := S) hν h0
    field_simp

theorem condEnt_eq (hν : ∀ σ, 0 ≤ ν σ) (S : Finset V) :
    condEnt ν μ S = ∑ σ, ν σ * Real.log ((ν σ / margin S ν σ) / (μ σ / margin S μ σ)) := by
  have h := tower hν S (fun σ τ => Real.log (pinned S ν τ σ / pinned S μ τ σ)) fun σ τ h => by
    rw [pinned_congr h, pinned_congr (p := μ) h]
  refine h.trans (Finset.sum_congr rfl fun σ _ => ?_)
  simp [pinned, Agree.refl]

/-- The conditional probability of the spin at a new site. -/
theorem margin_insert (hν : ∀ σ, 0 ≤ ν σ) {σ : V → Bool} (h : 0 < margin S ν σ) (i : V) :
    margin (insert i S) ν σ =
      margin S ν σ * ((1 + spin (σ i) * smean (pinned S ν σ) i) / 2) := by
  have hl := pinned_isLaw hν h
  have h1 := sum_mul_spin_fun hl i fun b => if b = σ i then 1 else 0
  have h2 : ∑ ω, pinned S ν σ ω * (if ω i = σ i then 1 else 0) =
      margin (insert i S) ν σ / margin S ν σ := by
    rw [margin, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold pinned
    simp only [agree_insert]
    by_cases ha : Agree S ω σ <;> by_cases hb : ω i = σ i <;> simp [ha, hb]
  rw [h2, div_eq_iff h.ne'] at h1
  rw [h1]
  cases hs : σ i <;> simp [spin] <;> ring

/-- The divergence of the spin at `i` between two laws, as an expectation. -/
theorem klB_eq_sum {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) (m : ℝ) :
    klB (smean p i) m =
      ∑ σ, p σ * Real.log ((1 + spin (σ i) * smean p i) / (1 + spin (σ i) * m)) := by
  rw [sum_mul_spin_fun hp i fun b => Real.log ((1 + spin b * smean p i) / (1 + spin b * m))]
  simp [klB, spin, sub_eq_add_neg]

/-- **The chain rule** for pinning one more site. -/
theorem condEnt_sub_insert (hν : IsLaw ν) (hμ : IsLaw μ) (hμ0 : ∀ σ, 0 < μ σ) (S : Finset V)
    (i : V) :
    condEnt ν μ S - condEnt ν μ (insert i S) =
      ∑ τ, ν τ * klB (smean (pinned S ν τ) i) (smean (pinned S μ τ) i) := by
  have h1 : ∑ τ, ν τ * klB (smean (pinned S ν τ) i) (smean (pinned S μ τ) i) =
      ∑ τ, ν τ * ∑ σ, pinned S ν τ σ * Real.log ((1 + spin (σ i) * smean (pinned S ν τ) i) /
        (1 + spin (σ i) * smean (pinned S μ τ) i)) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rcases (hν.nonneg τ).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [klB_eq_sum (pinned_isLaw hν.nonneg (margin_pos hν.nonneg h0))]
  rw [h1, tower hν.nonneg S _ fun σ τ h => by rw [pinned_congr h, pinned_congr (p := μ) h],
    condEnt_eq hν.nonneg, condEnt_eq hν.nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases (hν.nonneg σ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have a1 := margin_pos (S := S) hν.nonneg h0
  have a2 := margin_pos (S := insert i S) hν.nonneg h0
  have a3 := margin_pos (S := S) hμ.nonneg (hμ0 σ)
  have a4 := margin_pos (S := insert i S) hμ.nonneg (hμ0 σ)
  have b1 := margin_insert (S := S) hν.nonneg a1 i
  have b2 := margin_insert (S := S) hμ.nonneg a3 i
  have c1 : 0 < 1 + spin (σ i) * smean (pinned S ν σ) i := by
    rw [b1] at a2; have := pos_of_mul_pos_right a2 a1.le; linarith
  have c2 : 0 < 1 + spin (σ i) * smean (pinned S μ σ) i := by
    rw [b2] at a4; have := pos_of_mul_pos_right a4 a3.le; linarith
  have hμσ := hμ0 σ
  rw [← mul_sub, ← Real.log_div (by positivity) (by positivity), b1, b2]
  congr 2
  field_simp

theorem condEnt_empty (hν : IsLaw ν) (hμ : IsLaw μ) : condEnt ν μ ∅ = kl ν μ := by
  rw [condEnt_eq hν.nonneg, kl]
  simp [margin, hν.sum_eq_one, hμ.sum_eq_one]

theorem condEnt_univ (hν : IsLaw ν) (hμ0 : ∀ σ, 0 < μ σ) : condEnt ν μ univ = 0 := by
  rw [condEnt_eq hν.nonneg]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rcases (hν.nonneg σ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have e : ∀ p : (V → Bool) → ℝ, margin univ p σ = p σ := fun p => by simp [margin, agree_univ]
    rw [e, e, div_self h0.ne', div_self (hμ0 σ).ne']; simp

/-- The expected total divergence of the single spins at the free sites, `𝔼 ∑_{i ∈ F} D_i`. -/
def siteSum (ν μ : (V → Bool) → ℝ) (ρ : ℝ) : ℝ :=
  ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ Sᶜ, klB (smean (pinned S ν τ) i) (smean (pinned S μ τ) i)

theorem pinEnt_zero (hν : IsLaw ν) (hμ : IsLaw μ) : pinEnt ν μ 0 = kl ν μ := by
  rw [pinEnt_eq, sum_bern_zero, condEnt_empty hν hμ]

theorem pinEnt_one (hν : IsLaw ν) (hμ0 : ∀ σ, 0 < μ σ) : pinEnt ν μ 1 = 0 := by
  rw [pinEnt_eq, sum_bern_one, condEnt_univ hν hμ0]

/-- **The derivative formula (2.3).** -/
theorem hasDerivAt_pinEnt (hν : IsLaw ν) (hμ : IsLaw μ) (hμ0 : ∀ σ, 0 < μ σ) (ρ : ℝ) :
    ∃ D : ℝ, HasDerivAt (pinEnt ν μ) D ρ ∧ (1 - ρ) * D = -siteSum ν μ ρ := by
  refine ⟨_, hasDerivAt_sum_bern (condEnt ν μ) ρ, ?_⟩
  rw [one_sub_mul_deriv_bern, siteSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_neg]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← condEnt_sub_insert hν hμ hμ0]; ring

end CriticalMixing.IsingUpper
