import CriticalMixing.Ising.Upper.Interfaces
import CriticalMixing.Ising.Upper.ChainRule
import CriticalMixing.Ising.Upper.SiteBounds
import CriticalMixing.Ising.Upper.Integration

/-!
# Entropy dissipation from the three lemmas (Section 2.3)

`isingDissipation_of` proves `SignedDissipation` from Lemmas 2.1, 2.2 and 2.3. Write `H(ρ)` for the
pinned entropy, `H = H(0)` and `A` for the dissipation.

* `siteSum_le_sqrt` is (2.11): `H(ρ)` stays above `H / 2` up to a density `s` of order `√(H / n)`.
* `pinEnt_le_of_cost` is (2.7): `H(r) ≤ C_r A`.
* `siteSum_le_low` is (2.14), the differential inequality at low densities.
* `sum_bound` integrates it: `s H(s) ≤ C A` for every `s ≤ 1 / 2`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {G : SimpleGraph V}
  {ν : (V → Bool) → ℝ}

/-- The critical Ising law without pins. -/
abbrev isingLaw [Interaction] (Δ : ℕ) (G : SimpleGraph V) : (V → Bool) → ℝ := gibbs (isingWeight (signedBeta Δ) G)

theorem pinned_isingLaw [Interaction] (Δ : ℕ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) :
    pinned S (isingLaw Δ G) τ = critLaw Δ G S τ 0 := pinned_gibbs _ G S τ

theorem smean_crit_lt_one [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) {S : Finset V} {i : V}
    (hi : i ∈ Sᶜ) (τ : V → Bool) : |smean (critLaw Δ G S τ 0) i| < 1 :=
  (abs_smean_critLaw_le hΔ hG (Finset.mem_compl.1 hi) τ).trans_lt (by norm_num)

/-- The expectation over the pins: a pointwise bound for feasible pins suffices. -/
theorem pinE_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hν : IsLaw ν)
    {f g : Finset V → (V → Bool) → ℝ} (h : ∀ S τ, 0 < ν τ → f S τ ≤ g S τ) :
    ∑ S, bern ρ S * ∑ τ, ν τ * f S τ ≤ ∑ S, bern ρ S * ∑ τ, ν τ * g S τ := by
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (bern_nonneg h0 h1 S)
  refine Finset.sum_le_sum fun τ _ => ?_
  rcases (hν.nonneg τ).eq_or_lt with h2 | h2
  · rw [← h2]; simp
  · exact mul_le_mul_of_nonneg_left (h S τ h2) h2.le

theorem pinE_add (ρ : ℝ) (ν : (V → Bool) → ℝ) (f g : Finset V → (V → Bool) → ℝ) :
    ∑ S, bern ρ S * ∑ τ, ν τ * (f S τ + g S τ) =
      ∑ S, bern ρ S * ∑ τ, ν τ * f S τ + ∑ S, bern ρ S * ∑ τ, ν τ * g S τ := by
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib]

theorem pinE_const_mul (ρ c : ℝ) (ν : (V → Bool) → ℝ) (f : Finset V → (V → Bool) → ℝ) :
    ∑ S, bern ρ S * ∑ τ, ν τ * (c * f S τ) = c * ∑ S, bern ρ S * ∑ τ, ν τ * f S τ := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun τ _ => by ring

theorem pinE_const (ρ c : ℝ) (hν : IsLaw ν) :
    ∑ S : Finset V, bern ρ S * ∑ τ, ν τ * c = c := by
  simp_rw [← Finset.sum_mul]
  rw [hν.sum_eq_one, sum_bern]; ring

theorem feasible (hν : IsLaw ν) (S : Finset V) {τ : V → Bool} (h : 0 < ν τ) :
    IsLaw (pinned S ν τ) ∧ ∀ σ, ¬ Agree S σ τ → pinned S ν τ σ = 0 :=
  ⟨pinned_isLaw hν.nonneg (margin_pos hν.nonneg h), fun _ h' => pinned_eq_zero h'⟩

theorem siteSum_nonneg [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : 0 ≤ siteSum ν (isingLaw Δ G) ρ := by
  have h := pinE_mono (f := fun _ _ => 0) (g := fun S τ => ∑ i ∈ Sᶜ, klB (smean (pinned S ν τ) i)
    (smean (pinned S (isingLaw Δ G) τ) i)) h0 h1 hν fun S τ hτ => by
      refine Finset.sum_nonneg fun i hi => ?_
      rw [pinned_isingLaw]
      exact klB_nonneg (abs_smean_le_one (feasible hν S hτ).1 i) (smean_crit_lt_one hΔ hG hi τ)
  simpa [siteSum] using h

theorem pinEnt_nonneg [Interaction] (hν : IsLaw ν) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    0 ≤ pinEnt ν (isingLaw Δ G) ρ := by
  have h := pinE_mono (f := fun _ _ => 0)
    (g := fun S τ => kl (pinned S ν τ) (pinned S (isingLaw Δ G) τ)) h0 h1 hν fun S τ hτ => by
      rw [pinned_isingLaw]
      exact kl_nonneg' (feasible hν S hτ).1 critLaw_isLaw fun σ h =>
        pinned_eq_zero fun h' => (pinLaw_pos h').ne' h
  simpa [pinEnt] using h

/-- The bound `D_i ≤ 8 ζ_i ^ 2`, summed over a set of free sites. -/
theorem sum_klB_le_sq [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {S I : Finset V}
    (hI : I ⊆ Sᶜ) {τ : V → Bool} (hτ : 0 < ν τ) :
    ∑ i ∈ I, klB (smean (pinned S ν τ) i) (smean (critLaw Δ G S τ 0) i) ≤
      8 * ∑ i ∈ I, disc Δ G ν S τ i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hv := svar_critLaw_ge hΔ hG (Finset.mem_compl.1 (hI hi)) τ
  refine (klB_le (abs_smean_le_one (feasible hν S hτ).1 i)
    (smean_crit_lt_one hΔ hG (hI hi) τ)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  unfold disc
  nlinarith [sq_nonneg (smean (pinned S ν τ) i - smean (critLaw Δ G S τ 0) i)]

section Slope

variable {H : ℝ → ℝ}

/-- `H(ρ)` decreases. -/
theorem pinEnt_antitone [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pinEnt ν (isingLaw Δ G) b ≤ pinEnt ν (isingLaw Δ G) a := by
  choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
    (gibbs_ising_pos (signedBeta Δ) G)
  have h := le_add_of_slope (H := fun ρ => -pinEnt ν (isingLaw Δ G) ρ) (D := fun ρ => -D ρ)
    (L := 0) hab (fun ρ => (hD ρ).neg) fun ρ h1 h2 => by
      have h3 := siteSum_nonneg hΔ hG hν (ha.trans h1) (h2.le.trans hb)
      have h4 := hDe ρ
      have h5 : 0 < 1 - ρ := by linarith
      have h6 : D ρ ≤ 0 := by
        by_contra h7
        have := mul_pos h5 (not_le.1 h7)
        linarith
      linarith
  linarith

end Slope

/-- The bound (2.11) in integrated form. -/
theorem siteSum_le_sqrt [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {C₁ : ℝ}
    (hC₁ : 0 < C₁) (hn : 0 < Fintype.card V)
    (h21 : ∀ (S : Finset V) (τ : V → Bool) (ξ : (V → Bool) → ℝ), IsLaw ξ →
      (∀ σ, ¬ Agree S σ τ → ξ σ = 0) → ∀ ε : ℝ, 0 < ε →
        ∑ i with ε < |smean ξ i - smean (critLaw Δ G S τ 0) i|,
          (smean ξ i - smean (critLaw Δ G S τ 0) i) ^ 2 ≤ C₁ * kl ξ (critLaw Δ G S τ 0) / ε ^ 2)
    (hH : 0 < kl ν (isingLaw Δ G)) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    siteSum ν (isingLaw Δ G) ρ ≤ 16 * √(Fintype.card V * C₁ * kl ν (isingLaw Δ G)) := by
  set n : ℝ := (Fintype.card V : ℝ) with hnd
  have hn0 : 0 < n := by rw [hnd]; exact_mod_cast hn
  set lam := √(n * C₁ * kl ν (isingLaw Δ G)) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlam2 : lam ^ 2 = n * C₁ * kl ν (isingLaw Δ G) := Real.sq_sqrt (by positivity)
  have key : siteSum ν (isingLaw Δ G) ρ ≤ ∑ S, bern ρ S * ∑ τ, ν τ *
      (8 * lam + 8 * n * C₁ / lam * kl (pinned S ν τ) (pinned S (isingLaw Δ G) τ)) := by
    refine pinE_mono h0 h1 hν fun S τ hτ => ?_
    simp only [pinned_isingLaw]
    obtain ⟨hl, hs⟩ := feasible hν S hτ
    set k := kl (pinned S ν τ) (critLaw Δ G S τ 0) with hk
    have hk0 : 0 ≤ k := kl_nonneg' hl critLaw_isLaw fun σ h =>
        pinned_eq_zero fun h' => (pinLaw_pos h').ne' h
    refine (sum_klB_le_sq hΔ hG hν subset_rfl hτ).trans ?_
    have hε : 0 < √(lam / n) := Real.sqrt_pos.2 (by positivity)
    have h2 := sum_sq_le_tail Sᶜ (fun i => disc Δ G ν S τ i) (h21 S τ _ hl hs _ hε)
    rw [Real.sq_sqrt (by positivity), ← hk, ← hnd] at h2
    have e : 8 * (n * (lam / n) + C₁ * k / (lam / n)) = 8 * lam + 8 * n * C₁ / lam * k := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  rw [pinE_add, pinE_const _ _ hν, pinE_const_mul] at key
  change _ ≤ _ + _ * pinEnt ν (isingLaw Δ G) ρ at key
  have h4 := pinEnt_antitone hΔ hG hν le_rfl h0 h1
  rw [pinEnt_zero hν (gibbs_ising_isLaw _ G)] at h4
  have h5 : 8 * n * C₁ / lam * kl ν (isingLaw Δ G) = 8 * lam := by
    rw [div_mul_eq_mul_div, div_eq_iff hlam0.ne']; linarith
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 8 * n * C₁ / lam by positivity)
  linarith

/-- The first half of Lemma 2.2 gives (2.7). -/
theorem pinEnt_le_of_cost [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {C₂ A : ℝ} {M : ℕ}
    (hC₂ : 0 < C₂) (hA : 0 ≤ A)
    (h22 : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ Sᶜ, disc Δ G ν S τ i ^ 2 ≤ C₂ * (1 - ρ) / ρ ^ M * A)
    {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    pinEnt ν (isingLaw Δ G) r ≤ 8 * C₂ / r ^ M * A := by
  choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
    (gibbs_ising_pos (signedBeta Δ) G)
  have h := le_add_of_slope (L := 8 * C₂ / r ^ M * A) h1 hD fun ρ h2 h3 => by
    have hρ : 0 < ρ := h0.trans_le h2
    have h4 : siteSum ν (isingLaw Δ G) ρ ≤ 8 * (C₂ * (1 - ρ) / ρ ^ M * A) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h22 ρ hρ h3.le) (by norm_num))
      rw [← pinE_const_mul]
      refine pinE_mono hρ.le h3.le hν fun S τ hτ => ?_
      simp only [pinned_isingLaw]
      exact sum_klB_le_sq hΔ hG hν subset_rfl hτ
    have h5 : 0 < 1 - ρ := by linarith
    have h6 : (1 - ρ) * -D ρ ≤ (1 - ρ) * (8 * C₂ / ρ ^ M * A) := by
      have e : (1 - ρ) * (8 * C₂ / ρ ^ M * A) = 8 * (C₂ * (1 - ρ) / ρ ^ M * A) := by ring
      rw [e, mul_neg, hDe, neg_neg]; exact h4
    refine (le_of_mul_le_mul_left h6 h5).trans ?_
    have h7 : r ^ M ≤ ρ ^ M := pow_le_pow_left₀ h0.le h2 M
    have h8 : 0 < r ^ M := by positivity
    gcongr
  rw [pinEnt_one hν (gibbs_ising_pos _ G)] at h
  have h9 : 0 ≤ 8 * C₂ / r ^ M * A := by positivity
  nlinarith

/-- The differential inequality (2.14) before dividing by `1 - ρ`. -/
theorem siteSum_le_low [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν) {C C₁ α ρ Q : ℝ}
    (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hα0 : 0 < α) (hα : α ≤ 1 / 3) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h21 : ∀ (S : Finset V) (τ : V → Bool) (ξ : (V → Bool) → ℝ), IsLaw ξ →
      (∀ σ, ¬ Agree S σ τ → ξ σ = 0) → ∀ ε : ℝ, 0 < ε →
        ∑ i with ε < |smean ξ i - smean (critLaw Δ G S τ 0) i|,
          (smean ξ i - smean (critLaw Δ G S τ 0) i) ^ 2 ≤ C₁ * kl ξ (critLaw Δ G S τ 0) / ε ^ 2)
    (h21' : ∀ (S : Finset V) (τ : V → Bool) (a : V → ℝ) (s : ℝ), (∀ i, |a i| ≤ s) → ∀ i,
      |smean (critLaw Δ G S τ a) i - smean (critLaw Δ G S τ 0) i| ≤ C₁ * s ^ (1 / 3 : ℝ))
    {B : Finset V → Finset V} (hB : ∀ S, B S ⊆ Sᶜ)
    (h23 : ∀ S, ∀ i ∈ Sᶜ, i ∉ B S → ∀ (τ : V → Bool) (a : V → ℝ), (∀ j, |a j| ≤ 16 * ρ) →
      ρ * ∑ j, |scov (critLaw Δ G S τ a) i j| ≤ (1 + C * ρ ^ α) * svar (critLaw Δ G S τ a) i)
    (hQ : ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ B S, disc Δ G ν S τ i ^ 2 ≤ Q) :
    siteSum ν (isingLaw Δ G) ρ ≤
      (1 + lowConst C C₁ * ρ ^ α) / ρ * pinEnt ν (isingLaw Δ G) ρ + 8 * Q := by
  have key : siteSum ν (isingLaw Δ G) ρ ≤ ∑ S, bern ρ S * ∑ τ, ν τ *
      ((1 + lowConst C C₁ * ρ ^ α) / ρ * kl (pinned S ν τ) (pinned S (isingLaw Δ G) τ) +
        8 * ∑ i ∈ B S, disc Δ G ν S τ i ^ 2) := by
    refine pinE_mono hρ.le hρ1 hν fun S τ hτ => ?_
    simp only [pinned_isingLaw]
    obtain ⟨hl, hs⟩ := feasible hν S hτ
    rw [← Finset.sum_sdiff (hB S)]
    refine add_le_add ?_ (sum_klB_le_sq hΔ hG hν (hB S) hτ)
    refine sum_klB_low hρ hρ1 hα0 hα hC hC₁ hl hs (fun i hi => ?_) (h21 S τ _ hl hs) (h21' S τ)
      fun i hi a ha => ?_
    · exact svar_critLaw_ge hΔ hG (Finset.mem_compl.1 (Finset.mem_sdiff.1 hi).1) τ
    · exact h23 S i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2 τ a ha
  rw [pinE_add, pinE_const_mul, pinE_const_mul] at key
  change _ ≤ _ * pinEnt ν (isingLaw Δ G) ρ + _ at key
  linarith

/-- The bound (2.15): `s H(s) ≤ C A` for `0 < s ≤ 1 / 2`. -/
theorem exists_sum_bound [Interaction] (h21 : MarginalMeans) (h22 : DiscrepancyCost)
    (h23 : InfluenceAfterPinning) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
      3 ≤ Δ → G.maxDegree ≤ Δ → ∀ ν : (V → Bool) → ℝ, IsLaw ν →
        0 ≤ diss (isingWeight (signedBeta Δ) G) ν ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
          s * pinEnt ν (isingLaw Δ G) s ≤ C * diss (isingWeight (signedBeta Δ) G) ν := by
  obtain ⟨C₁, hC₁, h21⟩ := h21
  obtain ⟨C₂, M, hC₂, h22⟩ := h22
  obtain ⟨θ, α, C, hθ, hθ2, hα0, hα, hC, h23⟩ := h23 M
  have hL0 := lowConst_nonneg hC.le hC₁.le
  set L₀ := lowConst C C₁ with hL₀
  set K := 3 * L₀ + 2 with hK
  set E := θ * Real.exp (K / α * θ ^ α) with hE
  have hE0 : 0 < E := by positivity
  refine ⟨(E + 1) * (8 * C₂ / θ ^ M + 16 * C₂), by positivity, ?_⟩
  intro V _ _ G Δ hΔ hG ν hν
  set A := diss (isingWeight (signedBeta Δ) G) ν with hAd
  have hA : 0 ≤ A := by
    have h := (h22 V G Δ hΔ hG ν hν (1 / 2) (by norm_num)).1 (by norm_num)
    have h' : 0 ≤ ∑ S, bern (1 / 2 : ℝ) S * ∑ τ, ν τ * ∑ i ∈ Sᶜ, disc Δ G ν S τ i ^ 2 :=
      Finset.sum_nonneg fun S _ => mul_nonneg (bern_nonneg (by norm_num) (by norm_num) S)
        (Finset.sum_nonneg fun τ _ => mul_nonneg (hν.nonneg τ)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))
    exact nonneg_of_mul_nonneg_right (h'.trans h) (by positivity)
  refine ⟨hA, ?_⟩
  have h27 : ∀ r : ℝ, 0 < r → r ≤ 1 → pinEnt ν (isingLaw Δ G) r ≤ 8 * C₂ / r ^ M * A :=
    fun r h0 h1 => pinEnt_le_of_cost hΔ hG hν hC₂ hA
      (fun ρ hρ hρ1 => (h22 V G Δ hΔ hG ν hν ρ hρ).1 hρ1) h0 h1
  have hθ1 := h27 θ hθ (by linarith)
  have hMA : 0 ≤ 8 * C₂ / θ ^ M * A := by positivity
  have hCA : 0 ≤ 16 * C₂ * A := by positivity
  intro s hs hs2
  rcases le_total s θ with hsθ | hsθ
  · choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
      (gibbs_ising_pos (signedBeta Δ) G)
    have hslope : ∀ ρ, 0 < ρ → ρ ≤ θ →
        -D ρ ≤ (1 + K * ρ ^ α) / ρ * pinEnt ν (isingLaw Δ G) ρ + 16 * C₂ * A := by
      intro ρ hρ hρθ
      obtain ⟨B, hB, hBp, hBi⟩ := h23 V G Δ hΔ hG ρ hρ hρθ
      have h1 := siteSum_le_low hΔ hG hν hC.le hC₁.le hα0 hα hρ (by linarith)
        (fun S τ => (h21 V G Δ hΔ hG S τ).1) (fun S τ => (h21 V G Δ hΔ hG S τ).2) hB hBi
        ((h22 V G Δ hΔ hG ν hν ρ hρ).2 (by linarith) B hB hBp)
      rw [← hL₀] at h1
      set x := ρ ^ α with hx
      have hx0 : 0 < x := Real.rpow_pos_of_pos hρ α
      have hx1 : x ≤ 1 := Real.rpow_le_one hρ.le (by linarith) hα0.le
      have hρx : ρ ≤ x := by
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
          _ ≤ ρ ^ α := Real.rpow_le_rpow_of_exponent_ge hρ (by linarith) (by linarith)
      have hP := pinEnt_nonneg (Δ := Δ) (G := G) hν hρ.le (by linarith : ρ ≤ 1)
      set P := pinEnt ν (isingLaw Δ G) ρ with hPd
      have h5 : 0 < 1 - ρ := by linarith
      have h6 : 1 + L₀ * x ≤ (1 - ρ) * (1 + K * x) := by
        rw [hK]
        have a1 : ρ * (1 + (3 * L₀ + 2) * x) ≤ x + 1 / 2 * ((3 * L₀ + 2) * x) := by
          have a2 : ρ * ((3 * L₀ + 2) * x) ≤ 1 / 2 * ((3 * L₀ + 2) * x) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
        have a3 : 0 ≤ L₀ * x := by positivity
        nlinarith
      have h7 : (1 + L₀ * x) / ρ * P ≤ (1 - ρ) * ((1 + K * x) / ρ * P) := by
        have e : (1 - ρ) * ((1 + K * x) / ρ * P) = (1 - ρ) * (1 + K * x) / ρ * P := by ring
        rw [e]; gcongr
      have h8 : 8 * (C₂ * A) ≤ (1 - ρ) * (16 * C₂ * A) := by nlinarith
      refine le_of_mul_le_mul_left ?_ h5
      rw [mul_neg, hDe, neg_neg, mul_add]
      linarith
    have h := integrate_low hθ hα0 (by positivity : 0 ≤ K) hCA (fun ρ _ _ => hD ρ)
      (fun ρ h1 h2 => pinEnt_nonneg hν h1.le (by linarith)) hslope hs hsθ
    rw [← hE] at h
    refine h.trans ?_
    have h9 : pinEnt ν (isingLaw Δ G) θ + 16 * C₂ * A * θ ≤
        8 * C₂ / θ ^ M * A + 16 * C₂ * A := by nlinarith
    calc E * (pinEnt ν (isingLaw Δ G) θ + 16 * C₂ * A * θ)
        ≤ (E + 1) * (8 * C₂ / θ ^ M * A + 16 * C₂ * A) := by
          refine (mul_le_mul_of_nonneg_left h9 hE0.le).trans ?_
          linarith
      _ = _ := by ring
  · have h1 := pinEnt_antitone hΔ hG hν hθ.le hsθ (by linarith : s ≤ 1)
    have h2 := pinEnt_nonneg (Δ := Δ) (G := G) hν hs.le (by linarith : s ≤ 1)
    calc s * pinEnt ν (isingLaw Δ G) s ≤ pinEnt ν (isingLaw Δ G) s :=
          mul_le_of_le_one_left h2 (by linarith)
      _ ≤ 8 * C₂ / θ ^ M * A + 16 * C₂ * A := by linarith
      _ ≤ (E + 1) * (8 * C₂ / θ ^ M * A + 16 * C₂ * A) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

/-- Entropy dissipation on every finite graph of maximum degree at most `Δ`. -/
theorem dissipation_of [Interaction] (h21 : MarginalMeans) (h22 : DiscrepancyCost)
    (h23 : InfluenceAfterPinning) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
      3 ≤ Δ → G.maxDegree ≤ Δ → 0 < Fintype.card V → ∀ ν : (V → Bool) → ℝ, IsLaw ν →
        c * kl ν (isingLaw Δ G) ^ (3 / 2 : ℝ) / √(Fintype.card V : ℝ) ≤
          diss (isingWeight (signedBeta Δ) G) ν := by
  obtain ⟨C, hC, hmain⟩ := exists_sum_bound h21 h22 h23
  obtain ⟨C₁, hC₁, h21⟩ := h21
  set c₀ := 1 / (4 + 64 * √C₁) with hc₀
  have hsq0 : 0 ≤ √C₁ := Real.sqrt_nonneg _
  have hc0 : 0 < c₀ := by positivity
  have hc4 : c₀ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcC : 32 * c₀ * √C₁ ≤ 1 / 2 := by
    rw [hc₀, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  refine ⟨c₀ / (2 * C), by positivity, ?_⟩
  intro V _ _ G Δ hΔ hG hcard ν hν
  obtain ⟨hA, hs⟩ := hmain V G Δ hΔ hG ν hν
  set A := diss (isingWeight (signedBeta Δ) G) ν with hAd
  set H := kl ν (isingLaw Δ G) with hH
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hcard
  have hH0 : 0 ≤ H := kl_nonneg' hν (gibbs_ising_isLaw _ G) fun σ h =>
    absurd h (gibbs_ising_pos _ G σ).ne'
  rcases hH0.eq_or_lt with h0 | hHpos
  · rw [← h0, Real.zero_rpow (by norm_num)]; simpa using hA
  have hH3 : H ≤ 3 * n := kl_ising_le hΔ hG hν
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hsH : 0 < √H := Real.sqrt_pos.2 hHpos
  have hHs : √H * √H = H := Real.mul_self_sqrt hH0
  have hns : √n * √n = n := Real.mul_self_sqrt hn0.le
  have hHn : √H ≤ 2 * √n := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  set s := c₀ * (√H / √n) with hsd
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 1 / 2 := by
    have : √H / √n ≤ 2 := by rw [div_le_iff₀ hsn]; exact hHn
    calc s ≤ 1 / 4 * 2 := mul_le_mul hc4 this (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hhalf : H / 2 ≤ pinEnt ν (isingLaw Δ G) s := by
    choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
      (gibbs_ising_pos (signedBeta Δ) G)
    have h1 := le_add_of_slope (L := 32 * √(n * C₁ * H)) hs0.le hD fun ρ h2 h3 => by
      have h4 := siteSum_le_sqrt hΔ hG hν hC₁ hcard
        (fun S τ => (h21 V G Δ hΔ hG S τ).1) hHpos h2 (by linarith : ρ ≤ 1)
      rw [← hn, ← hH] at h4
      have h5 : 1 / 2 ≤ 1 - ρ := by linarith
      have h6 : (1 - ρ) * -D ρ ≤ (1 - ρ) * (32 * √(n * C₁ * H)) := by
        rw [mul_neg, hDe, neg_neg]
        refine h4.trans ?_
        nlinarith [Real.sqrt_nonneg (n * C₁ * H)]
      exact le_of_mul_le_mul_left h6 (by linarith)
    rw [pinEnt_zero hν (gibbs_ising_isLaw _ G), ← hH] at h1
    have e : 32 * √(n * C₁ * H) * (s - 0) = 32 * c₀ * √C₁ * H := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn0.le, hsd]
      rw [sub_zero]
      have e' : 32 * (√n * √C₁ * √H) * (c₀ * (√H / √n)) = 32 * c₀ * √C₁ * (√H * √H) := by
        field_simp
      rw [e', hHs]
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_right hcC hH0]
  have h1 := hs s hs0 hs2
  have h2 : s * (H / 2) ≤ C * A := (mul_le_mul_of_nonneg_left hhalf hs0.le).trans h1
  have e : H ^ (3 / 2 : ℝ) = H * √H := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hH0 (by norm_num)]; norm_num
  have e2 : c₀ / (2 * C) * H ^ (3 / 2 : ℝ) / √n = s * (H / 2) / C := by
    rw [e, hsd]; field_simp
  rw [e2, div_le_iff₀ hC]; linarith

/-- **Lemma 1.2** from Lemmas 2.1, 2.2 and 2.3. -/
theorem isingDissipation_of [Interaction] (h21 : MarginalMeans) (h22 : DiscrepancyCost)
    (h23 : InfluenceAfterPinning) : SignedDissipation := by
  obtain ⟨c, hc, h⟩ := dissipation_of h21 h22 h23
  refine ⟨c, hc, fun n Δ hΔ hn G hG ν hν => ?_⟩
  simpa using h (Fin n) G Δ hΔ hG (by simp; omega) ν hν

end CriticalMixing.IsingUpper
