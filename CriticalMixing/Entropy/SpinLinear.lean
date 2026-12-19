import CriticalMixing.Entropy.SpinRow

/-!
# Linear entropy dissipation at both critical Ising activities

The covariance bound retains half the initial entropy up to a pin density of
order one over the square root of the number of sites.
-/
noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.IsingUpper
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Interaction]
  {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}
  {δ : ℝ} {Δ : ℕ} {ν : (V → Bool) → ℝ}

theorem spin_discrepancy (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ)
    (hδ : 0 < δ) (hscale : δ * √(Fintype.card V : ℝ) ≤ 1)
    (hν : IsLaw ν) (hs : ∀ x, ¬Agree S x τ → ν x = 0) :
    (∑ i, (smean ν i - smean (critLaw Δ G S τ 0) i) ^ 2) ≤
      304 / δ * kl ν (critLaw Δ G S τ 0) := by
  let p := critLaw Δ G S τ 0
  have hp : IsLaw p := pinLaw_isLaw
  let x (i : V) := smean ν i - smean p i
  let a (i : V) := (δ / 152) * x i
  have h1 := dual_le_kl hν hp (fun y hy => hs y fun h => (pinLaw_pos h).ne' hy) (lin a)
  have h2 := log_mgf_le hp (f := lin a) (K := 152 / δ * ∑ i, a i ^ 2) fun u _ => by
    unfold p
    rw [tilt_critLaw]
    refine (crit_variance hΔ hG a).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [le_div_iff₀ hδ]
    nlinarith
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

theorem spin_site (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν)
    (hδ : 0 < δ) (hscale : δ * √(Fintype.card V : ℝ) ≤ 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    siteSum ν (isingLaw Δ G) ρ ≤ (2432 / δ) * kl ν (isingLaw Δ G) := by
  have key : siteSum ν (isingLaw Δ G) ρ ≤ ∑ S, bern ρ S * ∑ τ, ν τ *
      (2432 / δ * kl (pinned S ν τ) (pinned S (isingLaw Δ G) τ)) := by
    refine pinE_mono h0 h1 hν fun S τ hτ => ?_
    simp only [pinned_isingLaw]
    obtain ⟨hl, hs⟩ := feasible hν S hτ
    refine (sum_klB_le_sq hΔ hG hν subset_rfl hτ).trans ?_
    have h2 : (∑ i, disc Δ G ν S τ i ^ 2) ≤ 304 / δ * kl (pinned S ν τ) (critLaw Δ G S τ 0) := by
      simp only [disc]
      exact spin_discrepancy hΔ hG hδ hscale hl hs
    have h3 := Finset.sum_le_univ_sum_of_nonneg (s := Sᶜ)
      (f := fun i => disc Δ G ν S τ i ^ 2) (fun _ => sq_nonneg _)
    rw [show (2432 : ℝ) / δ = 8 * (304 / δ) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num)
  rw [pinE_const_mul] at key
  change _ ≤ _ * pinEnt ν (isingLaw Δ G) ρ at key
  have h := pinEnt_antitone hΔ hG hν le_rfl h0 h1
  rw [pinEnt_zero hν (gibbs_ising_isLaw _ G)] at h
  exact key.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem spin_half (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hν : IsLaw ν)
    (hδ : 0 < δ) (hscale : δ * √(Fintype.card V : ℝ) ≤ 1) :
    kl ν (isingLaw Δ G) / 2 ≤ pinEnt ν (isingLaw Δ G) (δ / 9728) := by
  have hδ1 : δ ≤ 1 := by
    have h : 1 ≤ √(Fintype.card V : ℝ) := Real.one_le_sqrt.mpr (by
      exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos))
    nlinarith
  have hp : 0 ≤ kl ν (isingLaw Δ G) :=
    kl_nonneg' hν (gibbs_ising_isLaw _ G) fun x h => absurd h (gibbs_ising_pos _ G x).ne'
  choose D hD hDe using hasDerivAt_pinEnt hν (gibbs_ising_isLaw (signedBeta Δ) G)
    (gibbs_ising_pos (signedBeta Δ) G)
  let H := kl ν (isingLaw Δ G)
  have hs : 0 ≤ δ / 9728 := by positivity
  have h1 := le_add_of_slope (L := 4864 / δ * H) hs hD fun ρ h2 h3 => by
    have h4 := spin_site hΔ hG hν hδ hscale h2 (by linarith : ρ ≤ 1)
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

theorem spin_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
      ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
      ∀ ν, IsLaw ν → c * kl ν (isingLaw Δ G) / √(n : ℝ) ≤
        diss (isingWeight (signedBeta Δ) G) ν := by
  obtain ⟨C, hC, h⟩ := exists_sum_bound marginalMeans discrepancyCost influenceAfterPinning
  refine ⟨1 / (19456 * C), by positivity, fun n Δ hΔ hn G hG ν hν => ?_⟩
  have hn' : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  let δ := 1 / √(n : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsc : δ * √(Fintype.card (Fin n) : ℝ) ≤ 1 := by
    rw [Fintype.card_fin]
    exact le_of_eq (div_mul_cancel₀ _ (show √(n : ℝ) ≠ 0 by positivity))
  have hδ1 : δ ≤ 1 := by
    have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn')
    rw [Fintype.card_fin] at hsc
    nlinarith
  have h1 := spin_half hΔ hG hν hδ hsc
  have h2 := (h (Fin n) G Δ hΔ hG ν hν).2 (δ / 9728) (by positivity) (by linarith)
  have h3 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ / 9728)).trans h2
  calc
    _ = δ / 9728 * (kl ν (isingLaw Δ G) / 2) / C := by unfold δ; ring
    _ ≤ _ := (div_le_iff₀ hC).mpr (by rw [mul_comm _ C]; exact h3)

end CriticalMixing.IsingUpper
