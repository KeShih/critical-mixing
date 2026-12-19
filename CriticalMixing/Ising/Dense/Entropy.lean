import CriticalMixing.Ising.Dense.Variance
import CriticalMixing.Ising.Dissipation

/-!
# Linear entropy dissipation in the dense regime

Use the uniform covariance estimate only for the initial interval of pin
densities. The critical pinning argument controls the remaining entropy.
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalMixing.IsingDense
open IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]
variable {b : ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}
  {δ : ℝ} {Δ : ℕ} {ν : (V → Bool) → ℝ}

theorem gap_discrepancy (hb : 0 ≤ b) (hsize : b * Fintype.card V ≤ 6)
    (hδ : 0 < δ) (hgap : δ ≤ 1 - b * Fintype.card V / 2)
    (hν : IsLaw ν) (hs : ∀ x, ¬Agree S x τ → ν x = 0) :
    (∑ i, (smean ν i - smean (pinLaw (fun _ => -b) G S τ 0) i) ^ 2) ≤
      304 / δ * kl ν (pinLaw (fun _ => -b) G S τ 0) := by
  let p := pinLaw (fun _ => -b) G S τ 0
  have hp : IsLaw p := pinLaw_isLaw
  let x (i : V) := smean ν i - smean p i
  let a (i : V) := (δ / 152) * x i
  have h1 := dual_le_kl hν hp (fun y hy => hs y fun h => (pinLaw_pos h).ne' hy) (lin a)
  have h2 := log_mgf_le hp (f := lin a) (K := 152 / δ * ∑ i, a i ^ 2) fun u _ => by
    unfold p
    rw [tilt_pinLaw]
    exact var_lin_gap hb hsize hδ hgap a
  have h3 : mean ν (lin a) - mean p (lin a) = (δ / 152) * ∑ i, x i ^ 2 := by
    rw [mean_lin, mean_lin, ← sum_sub_distrib, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold a x
    ring
  have h4 : (∑ i, a i ^ 2) = (δ / 152) ^ 2 * ∑ i, x i ^ 2 := by
    simp only [a, mul_pow, Finset.mul_sum]
  have h5 : 152 / δ * (∑ i, a i ^ 2) = (δ / 152) * ∑ i, x i ^ 2 := by
    rw [h4, ← mul_assoc]; field_simp
  rw [h5] at h2
  change (∑ i, x i ^ 2) ≤ 304 / δ * kl ν p
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

local instance negative : Interaction := ⟨true⟩

theorem signed_negative (Δ : ℕ) : signedBeta Δ = -betaC Δ := by
  change (-1 : ℝ) * _ = _
  rw [neg_one_mul]

theorem site_gap (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν)
    (hsize : betaC Δ * Fintype.card V ≤ 6) (hδ : 0 < δ)
    (hgap : δ ≤ 1 - betaC Δ * Fintype.card V / 2) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    siteSum ν (isingLaw Δ G) ρ ≤ (2432 / δ) * kl ν (isingLaw Δ G) := by
  have key : siteSum ν (isingLaw Δ G) ρ ≤ ∑ S, bern ρ S * ∑ τ, ν τ *
      (2432 / δ * kl (pinned S ν τ) (pinned S (isingLaw Δ G) τ)) := by
    refine pinE_mono h0 h1 hν fun S τ hτ => ?_
    simp only [pinned_isingLaw]
    obtain ⟨hl, hs⟩ := feasible hν S hτ
    refine (sum_klB_le_sq hΔ hG hν subset_rfl hτ).trans ?_
    have h2 : (∑ i, disc Δ G ν S τ i ^ 2) ≤ 304 / δ * kl (pinned S ν τ) (critLaw Δ G S τ 0) := by
      simp only [disc, critLaw, signed_negative]
      exact gap_discrepancy (betaC_nonneg hΔ) hsize hδ hgap hl hs
    have h3 := Finset.sum_le_univ_sum_of_nonneg (s := Sᶜ)
      (f := fun i => disc Δ G ν S τ i ^ 2) (fun _ => sq_nonneg _)
    rw [show (2432 : ℝ) / δ = 8 * (304 / δ) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num)
  rw [pinE_const_mul] at key
  change _ ≤ _ * pinEnt ν (isingLaw Δ G) ρ at key
  have h := pinEnt_antitone hΔ hG hν le_rfl h0 h1
  rw [pinEnt_zero hν (gibbs_ising_isLaw _ G)] at h
  exact key.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem retain_half (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν)
    (hsize : betaC Δ * Fintype.card V ≤ 6) (hδ : 0 < δ)
    (hgap : δ ≤ 1 - betaC Δ * Fintype.card V / 2) :
    kl ν (isingLaw Δ G) / 2 ≤ pinEnt ν (isingLaw Δ G) (δ / 9728) := by
  have hδ1 : δ ≤ 1 := hgap.trans (sub_le_self _ (div_nonneg (mul_nonneg (betaC_nonneg hΔ)
    (Nat.cast_nonneg _)) (by norm_num)))
  have hp : 0 ≤ kl ν (isingLaw Δ G) :=
    kl_nonneg' hν (gibbs_ising_isLaw _ G) fun x h => absurd h (gibbs_ising_pos _ G x).ne'
  choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
    (gibbs_ising_pos (signedBeta Δ) G)
  let H := kl ν (isingLaw Δ G)
  have hs : 0 ≤ δ / 9728 := by positivity
  have h1 := le_add_of_slope (L := 4864 / δ * H) hs hD fun ρ h2 h3 => by
    have h4 := site_gap hΔ hG hν hsize hδ hgap h2 (by linarith : ρ ≤ 1)
    have h5 : 1 / 2 ≤ 1 - ρ := by linarith
    have h6 : (1 - ρ) * -D ρ ≤ (1 - ρ) * (4864 / δ * H) := by
      rw [mul_neg, hDe, neg_neg]
      refine h4.trans ?_
      change 2432 / δ * H ≤ _
      calc _ = (1 / 2 : ℝ) * (4864 / δ * H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (mul_nonneg (by positivity) hp)
    exact le_of_mul_le_mul_left h6 (by linarith)
  rw [pinEnt_zero hν (gibbs_ising_isLaw _ G)] at h1
  have e : 4864 / δ * H * (δ / 9728 - 0) = H / 2 := by field_simp; ring
  rw [e] at h1
  unfold H at h1
  exact (by change kl ν (gibbs (isingWeight (signedBeta Δ) G)) / 2 ≤
      pinEnt ν (gibbs (isingWeight (signedBeta Δ) G)) (δ / 9728); linarith)

/-- One constant for every graph and external size satisfying the gap condition. -/
theorem gap_dissipation :
    ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
      ∀ δ : ℝ, 0 < δ → betaC Δ * n ≤ 6 → δ ≤ 1 - betaC Δ * n / 2 →
      ∀ ν, IsLaw ν → c * δ * kl ν (gibbs (isingWeight (-betaC Δ) G)) ≤
        diss (isingWeight (-betaC Δ) G) ν := by
  obtain ⟨C, hC, h⟩ := exists_sum_bound marginalMeans discrepancyCost influenceAfterPinning
  refine ⟨1 / (19456 * C), by positivity, fun n Δ hΔ G hG δ hδ hsize hgap ν hν => ?_⟩
  have hδ1 : δ ≤ 1 := hgap.trans (sub_le_self _ (by
    have := betaC_nonneg hΔ
    positivity))
  have h1 := retain_half hΔ hG hν (by rwa [Fintype.card_fin]) hδ (by rwa [Fintype.card_fin])
  have h2 := (h (Fin n) G Δ hΔ hG ν hν).2 (δ / 9728) (by positivity) (by linarith)
  rw [← signed_negative]
  have h3 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / 9728)).trans h2
  change _ * _ * kl ν (isingLaw Δ G) ≤ _
  field_simp
  linarith

end CriticalMixing.IsingDense
