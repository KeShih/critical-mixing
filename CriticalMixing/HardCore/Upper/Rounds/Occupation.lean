import CriticalMixing.HardCore.Upper.Rounds.Deficit

/-!
# Lemma 7.3

The tilt parameters are `s = y³ δ^(A + 3) / (2 C₀ C)` for the sum of the deficits and
`v = y³ δ³ / (2 √t)` for a single test, with an absolute `y`. The combined exponent changes by at most
`(y δ)³` when an occupied vertex is removed, so the marginals change by a factor at most `C y δ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

open Shared (expZ expLaw mean_sub_log_le_kl expZ_pos expLaw_isLaw expLaw_expLaw)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The sum of the deficits with weights `W`. -/
def Gst {M : ℕ} (t : ℝ) (p : V → ℝ) (ρ : St V → Fin M → ℝ) (c : St V → Fin M → V → ℝ)
    (W : St V → ℝ) (X : V → Bool) : ℝ := ∑ Q, W Q * UQ t p (ρ Q) (c Q) X

theorem Gst_flip {M : ℕ} (t : ℝ) (p : V → ℝ) {ρ : St V → Fin M → ℝ} {c : St V → Fin M → V → ℝ}
    {W : St V → ℝ} (hρ : ∀ Q k, 0 ≤ ρ Q k) (hc : ∀ Q k z, 0 ≤ c Q k z) (hW : ∀ Q, 0 ≤ W Q)
    (X : V → Bool) (v : V) :
    |Gst t p ρ c W X - Gst t p ρ c W (Function.update X v false)| ≤
      ∑ Q, W Q * ∑ k, ρ Q k * c Q k v := by
  unfold Gst
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hW Q)]
  exact mul_le_mul_of_nonneg_left (UQ_flip t p (hρ Q) (hc Q) X v) (hW Q)

/-- The mean of one deficit under the tilt by the sum of all of them. -/
theorem mean_UQ_le (G : SimpleGraph V) {d : ℕ} {Ω : V → Ord V → ℝ} {t : ℝ} {ℓ : V → ℝ}
    (hℓ : ∀ v, 0 ≤ ℓ v) {C K CN y v : ℝ} {A M : ℕ} {ρ : St V → Fin M → ℝ}
    {c : St V → Fin M → V → ℝ} (hT : TestFamily G d Ω t ℓ C A ρ c) (hδ : 0 < del t) (hK : 0 < K)
    (hCN : 0 ≤ CN) (hy : 0 < y) (hyK : CN * y * K ≤ 1 / 2)
    (hcp : ∀ Q k, ∑ z, c Q k z * occ (hc G ℓ) z ≤ K) (hv : 0 ≤ v)
    (hvt : v * √t ≤ (y * del t) ^ 3 / 2)
    (hN : ∀ g : (V → Bool) → ℝ,
      (∀ σ z, hcW G ℓ σ ≠ 0 → |g σ - g (Function.update σ z false)| ≤ (y * del t) ^ 3) →
      ∀ z, |occ (tilt (hc G ℓ) g) z - occ (hc G ℓ) z| ≤ CN * (y * del t) * occ (hc G ℓ) z)
    (g₀ : (V → Bool) → ℝ)
    (hg₀ : ∀ σ z, |g₀ σ - g₀ (Function.update σ z false)| ≤ (y * del t) ^ 3 / 2) (Q : St V) :
    mean (expLaw (hc G ℓ) g₀) (UQ t (occ (hc G ℓ)) (ρ Q) (c Q)) ≤
      K * Real.exp (-(v * del t / 2)) := by
  have hπ := hc_isLaw G hℓ
  set π := hc G ℓ with hπd
  have hP := expLaw_isLaw hπ g₀
  have hp0 : ∀ z, 0 ≤ occ π z := fun z => (occ_mem hπ z).1
  have hη : 0 ≤ K * Real.exp (-(v * del t / 2)) := by positivity
  have h1 : ∀ k, mean (expLaw π g₀) (fun X => max (dfc (occ π) (c Q k) X - del t) 0) ≤
      K * Real.exp (-(v * del t / 2)) := by
    intro k
    refine excess_le hP hv hK.le hδ.le (fun X => ?_) ?_
    · refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hcp Q k)
      refine mul_le_mul_of_nonneg_left ?_ (hT.c_nonneg Q k z)
      split_ifs <;> linarith
    · rw [expLaw_expLaw hπ, ← tilt_eq, mean_dfc (by rw [tilt_eq]; exact expLaw_isLaw hπ _)]
      have h2 := hN (fun X => g₀ X + v * dfc (occ π) (c Q k) X) fun σ z _ => by
        have e : g₀ σ + v * dfc (occ π) (c Q k) σ - (g₀ (Function.update σ z false) +
            v * dfc (occ π) (c Q k) (Function.update σ z false)) =
            (g₀ σ - g₀ (Function.update σ z false)) + v * (dfc (occ π) (c Q k) σ -
              dfc (occ π) (c Q k) (Function.update σ z false)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hv]
        have h3 : v * |dfc (occ π) (c Q k) σ - dfc (occ π) (c Q k) (Function.update σ z false)| ≤
            v * √t := mul_le_mul_of_nonneg_left
          ((dfc_flip (occ π) (hT.c_nonneg Q k) σ z).trans (hT.c_le Q k z)) hv
        linarith [hg₀ σ z]
      calc _ ≤ ∑ z, c Q k z * (CN * (y * del t) * occ π z) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hT.c_nonneg Q k z)
            have := (abs_le.1 (h2 z)).1
            linarith
        _ = CN * (y * del t) * ∑ z, c Q k z * occ π z := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ CN * (y * del t) * K := mul_le_mul_of_nonneg_left (hcp Q k) (by positivity)
        _ = CN * y * K * del t := by ring
        _ ≤ 1 / 2 * del t := mul_le_mul_of_nonneg_right hyK hδ.le
        _ = _ := by ring
  have e : mean (expLaw π g₀) (UQ t (occ π) (ρ Q) (c Q)) =
      ∑ k, ρ Q k * mean (expLaw π g₀) (fun X => max (dfc (occ π) (c Q k) X - del t) 0) := by
    simp only [← Shared.mean_mul_left]
    rw [← Shared.mean_sum]
    rfl
  rw [e]
  calc _ ≤ ∑ k, ρ Q k * (K * Real.exp (-(v * del t / 2))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (hT.rho_nonneg Q k)
    _ = (∑ k, ρ Q k) * (K * Real.exp (-(v * del t / 2))) := by rw [Finset.sum_mul]
    _ ≤ 1 * (K * Real.exp (-(v * del t / 2))) := mul_le_mul_of_nonneg_right (hT.rho_sum Q) hη
    _ = _ := one_mul _

/-- **Lemma 7.3.** -/
theorem occupationDeficit (hNT : NonlinearTilt) (hM : MarginalBounds) : OccupationDeficit := by
  intro C₀ C A hC₀ hC
  obtain ⟨CN, hCN, hNT⟩ := hNT
  obtain ⟨_, CM, _, hCM, hM⟩ := hM
  set K := C * CM with hKd
  have hK : 0 < K := by positivity
  set y := min 1 (1 / (2 * (CN * K))) with hyd
  have hy : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hyK : CN * y * K ≤ 1 / 2 := by
    calc CN * y * K = y * (CN * K) := by ring
      _ ≤ 1 / (2 * (CN * K)) * (CN * K) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp
  obtain ⟨T, hT, hT1, hsc⟩ := deficit_scale hK hy
  refine ⟨8 * C₀ * C / y ^ 3, T, A + 5, by positivity, hT, ?_⟩
  intro V _ _ G d ℓ ξ Ω t h0 htT hS hξ hΩ M ρ c hTF Cs hCs b hb
  have ht1 : t ≤ 1 := htT.trans hT1
  have hδ := del_pos h0 ht1
  have hδ1 := del_le_one h0 ht1
  have hst : 0 < √t := Real.sqrt_pos.2 h0
  have hd0 : (0 : ℝ) < d := by have := hS.two_le; positivity
  have hπ := hc_isLaw G hS.nonneg
  have hsupp : ∀ X, hc G ℓ X = 0 → ξ X = 0 := fun X h =>
    hξ.supp X ((hc_eq_zero G hS.nonneg X).1 h)
  have hD : 0 ≤ kl ξ (hc G ℓ) := Shared.kl_nonneg_of_ac hξ.toIsLaw hπ hsupp
  have hS1 : Sys G d ℓ (Real.exp 1) := sys_mono hS (Real.one_le_exp zero_le_one)
  have hcp : ∀ Q k, ∑ z, c Q k z * occ (hc G ℓ) z ≤ K := by
    intro Q k
    calc _ ≤ ∑ z, c Q k z * (CM / d) := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hM V G d ℓ hS1 z).2.2.2.1 (hTF.c_nonneg Q k z)
      _ = (∑ z, c Q k z) * (CM / d) := by rw [Finset.sum_mul]
      _ ≤ C * d * (CM / d) := mul_le_mul_of_nonneg_right (hTF.c_sum Q k) (by positivity)
      _ = K := by rw [hKd]; field_simp
  -- the weights of the costly queries
  set W : St V → ℝ := fun Q => if Q ∈ Cs then ∑ i, b i * pw G d Ω t i Q else 0 with hWd
  have hW0 : ∀ Q, 0 ≤ W Q := fun Q => by
    rw [hWd]; dsimp only
    split_ifs
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hb i).1 (pw_nonneg hΩ i Q)
    · exact le_rfl
  have hB : ∑ i, b i * prefSum G d Ω t (fun Q => if Q ∈ Cs then 1 else 0) i = ∑ Q, W Q := by
    simp only [prefSum_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [hWd]; dsimp only
    split_ifs <;> simp
  rw [hB]
  set Bs := ∑ Q, W Q with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun Q _ => hW0 Q
  -- the change of the sum of the deficits
  have hflip : ∀ X v, |Gst t (occ (hc G ℓ)) ρ c W X -
      Gst t (occ (hc G ℓ)) ρ c W (Function.update X v false)| ≤ C₀ * C * (del t)⁻¹ ^ A := by
    intro X v
    refine (Gst_flip t _ hTF.rho_nonneg hTF.c_nonneg hW0 X v).trans ?_
    have hg0 : ∀ Q, 0 ≤ ∑ k, ρ Q k * c Q k v := fun Q =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hTF.rho_nonneg Q k) (hTF.c_nonneg Q k v)
    calc ∑ Q, W Q * ∑ k, ρ Q k * c Q k v ≤
          ∑ Q, (∑ i, b i * pw G d Ω t i Q) * ∑ k, ρ Q k * c Q k v := by
          refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_right ?_ (hg0 Q)
          rw [hWd]; dsimp only
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun i _ => mul_nonneg (hb i).1 (pw_nonneg hΩ i Q)
      _ = ∑ i, b i * prefSum G d Ω t (fun Q => ∑ k, ρ Q k * c Q k v) i := by
          have e : ∀ Q, (∑ i, b i * pw G d Ω t i Q) * ∑ k, ρ Q k * c Q k v =
              ∑ i, b i * (pw G d Ω t i Q * ∑ k, ρ Q k * c Q k v) := fun Q => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
          rw [Finset.sum_congr rfl fun Q _ => e Q, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [prefSum_eq, Finset.mul_sum]
      _ ≤ ∑ i, C₀ / d * prefSum G d Ω t (fun Q => ∑ k, ρ Q k * c Q k v) i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i).2
            (prefSum_nonneg hΩ hg0 i)
      _ ≤ C₀ / d * (C * d * (del t)⁻¹ ^ A) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hTF.column v) (by positivity)
      _ = _ := by field_simp
  set s := y ^ 3 * del t ^ (A + 3) / (2 * C₀ * C) with hs
  have hs0 : 0 < s := by positivity
  set v := y ^ 3 * del t ^ 3 / (2 * √t) with hv
  have hv0 : 0 < v := by positivity
  set η := K * Real.exp (-(v * del t / 2)) with hη
  have hη1 : η ≤ del t ^ 2 * √t / 4 := hsc t h0 htT
  have hyδ1 : y * del t ≤ 1 := (mul_le_of_le_one_left hδ.le hy1).trans hδ1
  -- every deficit has small mean under the tilt
  have hU := mean_UQ_le G hS.nonneg hTF hδ hK hCN.le hy hyK hcp hv0.le (v := v)
    (by rw [hv, mul_pow]; refine le_of_eq ?_; field_simp)
    (fun g hg z => by
      have := (hNT V G d ℓ hS g ((y * del t) ^ 3) (by positivity)
        (pow_le_one₀ (by positivity) hyδ1) hg z).1
      rwa [← Real.rpow_natCast (y * del t) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this)
    (fun X => s * Gst t (occ (hc G ℓ)) ρ c W X) (fun X z => by
      rw [← mul_sub, abs_mul, abs_of_pos hs0]
      refine (mul_le_mul_of_nonneg_left (hflip X z) hs0.le).trans (le_of_eq ?_)
      rw [hs, mul_pow, pow_add, inv_pow]; field_simp)
  have hG : mean (expLaw (hc G ℓ) fun X => s * Gst t (occ (hc G ℓ)) ρ c W X)
      (Gst t (occ (hc G ℓ)) ρ c W) ≤ Bs * η := by
    unfold Gst at hU ⊢
    rw [Shared.mean_sum, hBs, Finset.sum_mul]
    refine Finset.sum_le_sum fun Q _ => ?_
    rw [Shared.mean_mul_left]
    exact mul_le_mul_of_nonneg_left (hU Q) (hW0 Q)
  -- the mean under the input law
  have hξG : Bs * (del t ^ 2 * √t / 2) ≤ mean ξ (Gst t (occ (hc G ℓ)) ρ c W) := by
    unfold Gst
    rw [Shared.mean_sum, hBs, Finset.sum_mul]
    refine Finset.sum_le_sum fun Q _ => ?_
    rw [Shared.mean_mul_left]
    by_cases hQ : Q ∈ Cs
    · exact mul_le_mul_of_nonneg_left (hCs Q hQ) (hW0 Q)
    · have : W Q = 0 := ite_eq_right hQ
      rw [this, zero_mul, zero_mul]
  have hvar := mean_sub_log_le_kl hξ.toIsLaw hπ hsupp
    fun X => s * Gst t (occ (hc G ℓ)) ρ c W X
  have hlog := log_expZ_le hπ fun X => s * Gst t (occ (hc G ℓ)) ρ c W X
  rw [Shared.mean_mul_left] at hvar hlog
  have k1 := mul_le_mul_of_nonneg_left hG hs0.le
  have k2 := mul_le_mul_of_nonneg_left hξG hs0.le
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη1 hBs0) hs0.le
  have k4 : Bs * (s * (del t ^ 2 * √t / 4)) ≤ kl ξ (hc G ℓ) := by linarith
  have k5 : Bs ≤ kl ξ (hc G ℓ) / (s * (del t ^ 2 * √t / 4)) :=
    (le_div_iff₀ (by positivity)).2 k4
  refine k5.trans (le_of_eq ?_)
  rw [hs, inv_pow, pow_add, pow_add]
  field_simp
  ring

end CriticalMixing.HardCoreUpper.Rounds
