import CriticalMixing.HardCore.Upper.Entropy.LargeMarginals
import CriticalMixing.Shared.CompareResponse

/-!
# Lemma 5.1

`marginalEntropy` follows from (5.2) and `Shared.cubicResponse` with the marginals `p_i` as weights. The
field hypothesis of the cubic response is `NonlinearTilt` for linear functions.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem lin_sub_update (h : V → ℝ) (σ : V → Bool) (v : V) :
    Shared.lin h σ - Shared.lin h (Function.update σ v false) = h v * Shared.occ σ v := by
  unfold Shared.lin
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · simp [Shared.occ]
  · intro i _ hi; simp [Shared.occ, hi]
  · intro h; exact absurd (mem_univ v) h

theorem sum_occ_le_NN {p : V → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hp : ∀ v, 0 ≤ p v)
    (h : ∀ v, p v ≤ C / d) (I : Finset V) : ∑ i ∈ I, p i ≤ C * NN V d := by
  calc ∑ i ∈ I, p i ≤ ∑ i, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => hp i
    _ ≤ ∑ _i : V, C / d := Finset.sum_le_sum fun i _ => h i
    _ = C * ((Fintype.card V : ℝ) / d) := by simp; ring
    _ ≤ C * NN V d := by unfold NN; nlinarith

/-- A sum over all sites splits into the large sites and the others. -/
theorem sum_split_large (p q : V → ℝ) (B : ℝ) (f : V → ℝ) :
    ∑ i, f i = ∑ i with B * p i < q i, f i + ∑ i with q i ≤ B * p i, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => B * p i < q i)]
  simp only [not_lt]

/-- **Lemma 5.1.** -/
theorem marginalEntropy (h₁ : LargeMarginals) (h₂ : NonlinearTilt) (h₃ : MarginalBounds) :
    MarginalEntropy := by
  obtain ⟨B, C₀, hB, hC₀, h₁⟩ := h₁
  obtain ⟨C₁, hC₁, h₂⟩ := h₂
  obtain ⟨c, C₂, hcp, hC₂, h₃⟩ := h₃
  set K : ℝ := C₁ + 4 * B / 3 with hK
  have hK0 : 0 < K := by positivity
  set κ : ℝ := 3 * K / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκB : B ≤ κ := by rw [hκ, hK]; nlinarith
  set S : ℝ := 2 * √(3 * κ ^ 3 * C₂)
  have hS0 : 0 ≤ S := by positivity
  refine ⟨B, C₀ + 16 * κ ^ 3 + S / c, hB, by positivity, ?_⟩
  intro V _ _ G d ℓ ξ hS hξ q p D
  have hℓ := hS.nonneg
  have hSe : Sys G d ℓ (Real.exp 1) := hS.weaken (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hM := h₃ V G d ℓ hSe
  have hπ := hc_isLaw G hℓ
  have hp0 : ∀ i, 0 ≤ p i := ent_occ_nonneg hπ
  have hq0 : ∀ i, 0 ≤ q i := ent_occ_nonneg hξ.toIsLaw
  have hq1 : ∀ i, q i ≤ 1 := Shared.marg_le_one hξ.toIsLaw
  have hpq : ∀ i, p i = 0 → q i = 0 := occ_ac hπ (hξ.ac hℓ)
  have hD : 0 ≤ D := Shared.kl_nonneg_of_ac hξ.toIsLaw hπ (hξ.ac hℓ)
  have hL : ∑ i with B * p i < q i, (berKL (q i) (p i) + |q i - p i|) ≤ C₀ * D :=
    h₁ V G d ℓ ξ hS hξ
  let I : Finset V := univ.filter fun i => 0 < p i ∧ q i ≤ B * p i
  have hI : ∀ i ∈ I, 0 < p i ∧ q i ≤ B * p i := fun i hi => (Finset.mem_filter.1 hi).2
  obtain ⟨hA, hT⟩ := Shared.cubicResponse V (hc G ℓ) ξ hπ hξ.toIsLaw (hξ.ac hℓ) I p K hK0
    (fun i hi => (hI i hi).1)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := hI i hi
      have h3 := hq0 i
      change |q i - p i| ≤ κ * p i
      rw [abs_le]
      constructor <;> nlinarith)
    (fun h b hb0 hb1 hhb _ i hi => by
      have h1 := (h₂ V G d ℓ hS (Shared.lin h) b hb0 hb1 (fun σ v _ => by
        rw [lin_sub_update, abs_mul]
        have h2 := abs_nonneg (h v)
        have h3 : |Shared.occ σ v| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [Shared.occ_nonneg σ v, Shared.occ_le_one σ v]
        nlinarith [hhb v, abs_nonneg (Shared.occ σ v)]) i).1
      change |occ (Shared.tilt (hc G ℓ) h) i - p i| ≤ C₁ * b ^ (1 / 3 : ℝ) * p i at h1
      refine h1.trans ?_
      have hb : 0 ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb0 _
      have h4 : C₁ ≤ K := by rw [hK]; linarith
      calc C₁ * b ^ (1 / 3 : ℝ) * p i ≤ K * b ^ (1 / 3 : ℝ) * p i := by
            gcongr; exact hp0 i
        _ = K * p i * b ^ (1 / 3 : ℝ) := by ring)
  refine ⟨hL.trans (mul_le_mul_of_nonneg_right ?_ hD), fun ε hε hε1 => ?_, ?_⟩
  · have : 0 ≤ S / c := by positivity
    nlinarith [pow_pos hκ0 3]
  · have e : (univ.filter fun i => q i ≤ B * p i ∧ ε * p i < |q i - p i|) =
        I.filter fun i => ε * p i < |q i - p i| := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(hp0 i).lt_of_ne fun h => ?_, h1⟩, h2⟩
        rw [← h, hpq i h.symm] at h2; simp at h2
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    rw [e]
    refine (hT ε hε).trans ?_
    change 16 * κ ^ 3 * D / ε ^ 2 ≤ _
    rw [div_mul_eq_mul_div]
    have : 0 ≤ S / c := by positivity
    gcongr
    linarith
  · have h1 : ∑ i with q i ≤ B * p i, berKL (q i) (p i) ≤
        1 / c * ∑ i ∈ I, (q i - p i) ^ 2 / p i := by
      rw [Finset.mul_sum]
      have hsub : I ⊆ univ.filter fun i => q i ≤ B * p i := fun i hi =>
        Finset.mem_filter.2 ⟨mem_univ i, (hI i hi).2⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_le_sum fun i hi => ?_
        have hp := (hI i hi).1
        have hc1 : c ≤ 1 - p i := (hM i).2.2.2.2
        refine (bernKL_le_chi (hq0 i) (hq1 i) hp (by linarith)).trans ?_
        rw [div_mul_div_comm, one_mul, mul_comm c]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hc1 hp.le)
      · intro i hi hi'
        have h2 : p i = 0 := by
          by_contra h
          exact hi' (Finset.mem_filter.2 ⟨mem_univ i, (hp0 i).lt_of_ne (Ne.symm h),
            (Finset.mem_filter.1 hi).2⟩)
        rw [h2, hpq i h2]; exact bernKL_self 0
    have h2 : ∑ i ∈ I, (q i - p i) ^ 2 / p i ≤ S * √(NN V d * D) := by
      refine hA.trans ?_
      change 2 * √(3 * κ ^ 3 * (∑ i ∈ I, p i) * D) ≤ 2 * √(3 * κ ^ 3 * C₂) * √(NN V d * D)
      rw [mul_assoc 2, ← Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      have h3 := sum_occ_le_NN hC₂.le hp0 (fun v => (hM v).2.2.2.1) I
      calc 3 * κ ^ 3 * (∑ i ∈ I, p i) * D ≤ 3 * κ ^ 3 * (C₂ * NN V d) * D := by gcongr
        _ = 3 * κ ^ 3 * C₂ * (NN V d * D) := by ring
    have h3 : ∑ i with B * p i < q i, berKL (q i) (p i) ≤ C₀ * D :=
      (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (abs_nonneg _)).trans hL
    rw [sum_split_large p q B]
    have hs := Real.sqrt_nonneg (NN V d * D)
    have h4 : 1 / c * ∑ i ∈ I, (q i - p i) ^ 2 / p i ≤ S / c * √(NN V d * D) := by
      calc _ ≤ 1 / c * (S * √(NN V d * D)) := by gcongr
        _ = _ := by ring
    have h5 : 0 ≤ S / c := by positivity
    have h6 := pow_pos hκ0 3
    nlinarith [mul_nonneg h5 hD, mul_nonneg h6.le hD, mul_nonneg h6.le hs, mul_nonneg hC₀.le hs]

end CriticalMixing.HardCoreUpper
