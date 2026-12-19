import CriticalMixing.Ising.Upper.Bernoulli
import CriticalMixing.Ising.Upper.Cost.Kernel

/-!
# The cost of exceptional sites

`discrepancyCost` is Lemma 2.2 of the Ising paper for the mean discrepancies. For fixed pins the
discrepancies are bounded by a matrix product applied to the square roots of the single-site costs. The
average over the pinned set replaces the product by its truncation at a geometric random length, and the
truncated product has norm polynomial in that length.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function
open scoped Classical

namespace CriticalMixing.IsingUpper

namespace Cost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The triangle inequality in `L²` of the pins. -/
theorem sum_sq_sqrt_le {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {u : V → ℝ}
    (hu : ∀ j, 0 ≤ u j) {b : Ω → V → ℝ} (hb : ∀ x j, 0 ≤ b x j) {A : V → ℝ}
    (hA : ∀ j, ∑ x, p x * b x j ≤ A j) :
    ∑ x, p x * (∑ j, u j * √(b x j)) ^ 2 ≤ (∑ j, u j * √(A j)) ^ 2 := by
  have h1 : ∀ j k, ∑ x, p x * (√(b x j) * √(b x k)) ≤ √(A j) * √(A k) := fun j k => by
    have h := Real.sum_sqrt_mul_sqrt_le (univ : Finset Ω) (f := fun x => p x * b x j)
      (g := fun x => p x * b x k) (fun x => mul_nonneg (hp x) (hb x j))
      fun x => mul_nonneg (hp x) (hb x k)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h.trans
      (mul_le_mul (Real.sqrt_le_sqrt (hA j)) (Real.sqrt_le_sqrt (hA k)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)))
    rw [Real.sqrt_mul (hp x), Real.sqrt_mul (hp x), mul_mul_mul_comm, Real.mul_self_sqrt (hp x)]
  calc ∑ x, p x * (∑ j, u j * √(b x j)) ^ 2
      = ∑ j, ∑ k, u j * u k * ∑ x, p x * (√(b x j) * √(b x k)) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ j, ∑ k, u j * u k * (√(A j) * √(A k)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h1 j k) (mul_nonneg (hu j) (hu k))
    _ = (∑ j, u j * √(A j)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem procF_nonneg (G : SimpleGraph V) {d : ℝ} (hd : 2 ≤ d) (N : ℕ) (F : Finset V) :
    Nonneg (procF G d N F) :=
  chain_nonneg (diagF_nonneg _) fun p hp =>
    Step.mat_nonneg G _ (steps_nonneg hd le_rfl p hp).1 (steps_nonneg hd le_rfl p hp).2

/-- The discrepancies for a fixed pinned set, averaged over the pins, see (4.2). -/
theorem disc_sq_le [Interaction] {G : SimpleGraph V} {Δ : ℕ} (hΔ : 3 ≤ Δ) {N : ℕ} (hN : 0 < N)
    {ν : (V → Bool) → ℝ} (hν : IsLaw ν) (S : Finset V) (i : V) :
    ∑ τ, ν τ * disc Δ G ν S τ i ^ 2 ≤
      4 * (∑ j, procF G ((Δ : ℝ) - 1) N Sᶜ i j * √(siteEnt (isingWeight (signedBeta Δ) G) ν j)) ^ 2 := by
  have hd : (2 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  set U := procF G ((Δ : ℝ) - 1) N Sᶜ with hU
  have hU0 : Nonneg U := procF_nonneg G hd N _
  let b : (V → Bool) → V → ℝ := fun τ j =>
    if ν τ = 0 then 0 else siteEnt (pinWeight (fun _ => signedBeta Δ) G S τ 0) (pinned S ν τ) j
  have hb : ∀ τ j, 0 ≤ b τ j := fun τ j => by
    simp only [b]
    split_ifs with h
    · exact le_rfl
    · have hl := pinned_isLaw hν.nonneg
        (margin_pos (S := S) hν.nonneg (lt_of_le_of_ne (hν.nonneg τ) (Ne.symm h)))
      exact siteEnt_nonneg' pinWeight_isWeight hl.nonneg
        (fun σ h => pinned_eq_zero fun h' => (pinWeight_pos h').ne' h) j
  have hA : ∀ j, ∑ τ, ν τ * b τ j ≤ siteEnt (isingWeight (signedBeta Δ) G) ν j := fun j => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_))
      (siteEnt_pins hν.nonneg (signedBeta Δ) G S j)
    by_cases h : ν τ = 0 <;> simp [b, h]
  have h1 : ∀ τ, ν τ * disc Δ G ν S τ i ^ 2 ≤ 4 * (ν τ * (∑ j, U i j * √(b τ j)) ^ 2) := fun τ => by
    rcases (hν.nonneg τ).eq_or_lt with h0 | h0
    · simp [← h0]
    have hl := pinned_isLaw hν.nonneg (margin_pos (S := S) hν.nonneg h0)
    have h2 := controls_crit (G := G) (S := S) (τ := τ) hΔ hN 0 (pinned S ν τ) hl.nonneg
      (fun σ h => pinned_eq_zero h) i
    have h3 : dev (pinned S ν τ) (pinLaw (fun _ => signedBeta Δ) G S τ 0) i = disc Δ G ν S τ i := by
      simp only [dev, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl.sum_eq_one, one_mul]
      rfl
    rw [h3, hl.sum_eq_one, ← hU] at h2
    have h4 : ∑ j, U i j * (2 * √(1 * siteEnt (pinWeight (fun _ => signedBeta Δ) G S τ 0)
        (pinned S ν τ) j)) = 2 * ∑ j, U i j * √(b τ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, ite_eq_right h0.ne', one_mul]
      ring
    rw [h4] at h2
    have h5 : disc Δ G ν S τ i ^ 2 ≤ (2 * ∑ j, U i j * √(b τ j)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc ν τ * disc Δ G ν S τ i ^ 2 ≤ ν τ * (2 * ∑ j, U i j * √(b τ j)) ^ 2 :=
          mul_le_mul_of_nonneg_left h5 h0.le
      _ = _ := by ring
  refine (Finset.sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sq_sqrt_le hν.nonneg (hU0 i) hb hA) (by norm_num)

/-- **The weighted bound** (4.3): `I S` is the set of sites that are counted. -/
theorem weighted_bound [Interaction] {G : SimpleGraph V} {Δ : ℕ} (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ)
    {ν : (V → Bool) → ℝ} (hν : IsLaw ν) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (I : Finset V → Finset V) {s c₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hc : 0 ≤ c₀)
    (hb : ∀ (i : V) (W : Finset V) (k : ℕ), k + 1 ≤ W.card →
      ∑ S, (if i ∈ I S then bern ρ S else 0) * (if W ⊆ Sᶜ then 1 else 0) ≤ c₀ * s ^ k) :
    ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ I S, disc Δ G ν S τ i ^ 2 ≤
      4 * Real.exp 216 * (216).factorial * c₀ / (1 - s) ^ 216 *
        diss (isingWeight (signedBeta Δ) G) ν := by
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdeg : ∀ v, G.degree v ≤ d + 1 := fun v => (G.degree_le_maxDegree v).trans hG
  set N := 36 * (Fintype.card V + 1) with hN
  set w := isingWeight (signedBeta (d + 1)) G with hw
  have hA0 : ∀ j, 0 ≤ siteEnt w ν j := fun j =>
    siteEnt_nonneg' (isingWeight_isWeight _ G) hν.nonneg
      (fun σ h => absurd h (isingWeight_pos _ G σ).ne') j
  set a : V → ℝ := fun j => √(siteEnt w ν j) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => Real.sqrt_nonneg _
  have e0 : (((d + 1 : ℕ) : ℝ) - 1) = d := by push_cast; ring
  have havg := fun i => (mono_proc (G := G) hd' N ha0 i).average hs0 hs1
    (fun S => if i ∈ I S then bern ρ S else 0) (hb i)
  choose T hT1 hT2 using havg
  have hT : ∑ i, T i ≤ Real.exp 216 * diss w ν * (216).factorial / (1 - s) ^ 216 := by
    have h1 := hasSum_sum (s := (univ : Finset V)) fun i _ => hT1 i
    simp only [← Finset.mul_sum] at h1
    refine moment_cutoff hs0 hs1 216 (mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => hA0 j)) (fun l => ?_) h1
    refine (procT_bound hd hdeg (le_refl N) l a).trans (le_of_eq ?_)
    simp only [ha, Real.sq_sqrt (hA0 _)]
    rfl
  calc ∑ S, bern ρ S * ∑ τ, ν τ * ∑ i ∈ I S, disc (d + 1) G ν S τ i ^ 2
      = ∑ S, ∑ i, (if i ∈ I S then bern ρ S else 0) * ∑ τ, ν τ * disc (d + 1) G ν S τ i ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ S, ∑ i, (if i ∈ I S then bern ρ S else 0) *
          (4 * (∑ j, procF G d N Sᶜ i j * a j) ^ 2) := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · have := disc_sq_le (G := G) hΔ (N := N) (by omega) hν S i
          rwa [e0] at this
        · split_ifs; exacts [bern_nonneg hρ0 hρ1 S, le_rfl]
    _ = 4 * ∑ i, ∑ S, (if i ∈ I S then bern ρ S else 0) * (∑ j, procF G d N Sᶜ i j * a j) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ 4 * ∑ i, c₀ * T i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hT2 i) (by norm_num)
    _ ≤ 4 * (c₀ * (Real.exp 216 * diss w ν * (216).factorial / (1 - s) ^ 216)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT hc) (by norm_num)
    _ = _ := by ring

/-- The probability that a given set is free. -/
theorem sum_bern_free (ρ : ℝ) (W : Finset V) :
    ∑ S, bern ρ S * (if W ⊆ Sᶜ then 1 else 0) = (1 - ρ) ^ W.card := by
  have h1 : ∀ S : Finset V, W ⊆ Sᶜ ↔ S ∈ (Wᶜ).powerset := fun S => by
    rw [Finset.mem_powerset, Finset.subset_compl_comm]
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ S ∈ (Wᶜ).powerset, bern ρ S =
      (1 - ρ) ^ W.card * (ρ ^ S.card * (1 - ρ) ^ ((Wᶜ).card - S.card)) := fun S hS => by
    have h3 := Finset.card_le_card (Finset.mem_powerset.1 hS)
    have h4 := Finset.card_add_card_compl W
    have h5 := Finset.card_add_card_compl S
    have : Sᶜ.card = W.card + ((Wᶜ).card - S.card) := by omega
    rw [bern, this, pow_add]; ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

end Cost

open Cost

/-- **Lemma 2.2 of the Ising paper**, endpoint and exceptional sites, for the mean discrepancies. -/
theorem discrepancyCost [Interaction] : DiscrepancyCost := by
  refine ⟨4 * Real.exp 216 * (216).factorial * 2 ^ 216, 432, by positivity, ?_⟩
  intro V _ _ G Δ hΔ hG ν hν ρ hρ
  have hdiss : 0 ≤ diss (isingWeight (signedBeta Δ) G) ν := Finset.sum_nonneg fun j _ =>
    siteEnt_nonneg' (isingWeight_isWeight _ G) hν.nonneg
      (fun σ h => absurd h (isingWeight_pos _ G σ).ne') j
  set K : ℝ := 4 * Real.exp 216 * (216).factorial with hK
  have hK0 : 0 < K := by positivity
  constructor
  · intro hρ1
    have hp : 0 ≤ 1 - ρ := by linarith
    have h := weighted_bound hΔ hG hν hρ.le hρ1 (fun S => Sᶜ) (s := 1 - ρ) (c₀ := 1 - ρ) hp
      (by linarith) hp fun i W k hk => by
        have h1 : ∀ S : Finset V, (if i ∈ Sᶜ then bern ρ S else 0) * (if W ⊆ Sᶜ then 1 else 0) ≤
            bern ρ S * if W ⊆ Sᶜ then 1 else 0 := fun S => by
          have := bern_nonneg hρ.le hρ1 S
          split_ifs <;> simp [this]
        refine (Finset.sum_le_sum fun S _ => h1 S).trans ?_
        rw [sum_bern_free, ← pow_succ']
        exact pow_le_pow_of_le_one hp (by linarith) hk
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hdiss)
    rw [sub_sub_cancel]
    have h2 : ρ ^ 432 ≤ ρ ^ 216 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
    have h3 : (1 : ℝ) ≤ 2 ^ 216 := one_le_pow₀ (by norm_num)
    refine div_le_div₀ (by positivity) ?_ (by positivity) h2
    refine mul_le_mul_of_nonneg_right ?_ hp
    exact le_mul_of_one_le_right hK0.le h3
  · intro hρ2 B _ hB
    have hρ1 : ρ ≤ 1 := by linarith
    have hp : 0 ≤ 1 - ρ := by linarith
    have hs : √(1 - ρ) ≤ 1 - ρ / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg ρ]
    have h := weighted_bound hΔ hG hν hρ.le hρ1 B (s := √(1 - ρ)) (c₀ := ρ ^ 216)
      (Real.sqrt_nonneg _) (by linarith) (by positivity) fun i W k hk => by
        have h1 := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Finset V))
          (f := fun S => if i ∈ B S then bern ρ S else 0)
          (g := fun S => bern ρ S * if W ⊆ Sᶜ then 1 else 0)
          (fun S => by
            have := bern_nonneg hρ.le hρ1 S
            split_ifs <;> simp [this])
          (fun S => by
            have := bern_nonneg hρ.le hρ1 S
            split_ifs <;> simp [this])
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_)) (h1.trans ?_)
        · have := bern_nonneg hρ.le hρ1 S
          split_ifs <;> simp [Real.mul_self_sqrt this]
        · rw [sum_bern_free, ← Finset.sum_filter]
          refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
          · refine (Real.sqrt_le_sqrt (hB i)).trans (le_of_eq ?_)
            rw [show ρ ^ 432 = (ρ ^ 216) ^ 2 by rw [← pow_mul], Real.sqrt_sq (by positivity)]
          · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hp]
            exact pow_le_pow_of_le_one hp (by linarith) (by omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hdiss)
    have h2 : ρ / 2 ≤ 1 - √(1 - ρ) := by linarith
    have h3 : (ρ / 2) ^ 216 ≤ (1 - √(1 - ρ)) ^ 216 := pow_le_pow_left₀ (by positivity) h2 _
    have h4 : 0 < (ρ / 2) ^ 216 := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) h4 h3).trans (le_of_eq ?_)
    rw [div_pow]; field_simp
    exact hK.symm

end CriticalMixing.IsingUpper
