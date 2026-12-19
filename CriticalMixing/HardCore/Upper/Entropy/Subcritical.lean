import CriticalMixing.HardCore.Upper.Entropy.Records
import CriticalMixing.HardCore.Upper.Entropy.SmallActivity
import CriticalMixing.HardCore.Upper.Entropy.WeightedSplit

/-!
# Lemma 5.3: reduction to small activities by occupation reports

Only occupation reports are given, up to the parameter `5`. The entropy then decays at rate at most
`C / r₀` by (5.6), which is always applied at `r₀`, since the activities stay below `e^{-r₀} λ_c`. At
the parameter `5` the degree times the activity is at most `1/4`, and `smallDissipation` applies.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The remaining entropy as a function of the report parameter -/

theorem compat_obs (X : V → Bool) (S E : Finset V) : Compat (obs X S E) X :=
  ⟨rfl, fun _ hv => (Finset.mem_filter.1 hv).2⟩

theorem continuous_lik (Y : Rec V) (X : V → Bool) : Continuous fun r => lik r Y X := by
  unfold lik
  split_ifs
  · fun_prop
  · exact continuous_const

theorem continuous_mass (p : (V → Bool) → ℝ) (Y : Rec V) : Continuous fun r => mass p r Y :=
  continuous_finsetSum _ fun X _ => continuous_const.mul (continuous_lik Y X)

theorem mass_pos {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) {Y : Rec V} {X : V → Bool}
    (hX : p X ≠ 0) (hY : Compat Y X) (r : ℝ) : 0 < mass p r Y := by
  refine Finset.sum_pos' (fun Z _ => mul_nonneg (hp Z) (lik_nonneg r Y Z)) ⟨X, mem_univ X, ?_⟩
  rw [lik, ite_eq_left hY]
  exact mul_pos ((hp X).lt_of_ne (Ne.symm hX)) (Real.exp_pos _)

theorem continuous_Frem {ν μ : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) (hμ : ∀ X, 0 ≤ μ X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (t : ℝ) : Continuous fun r => Frem ν μ t r := by
  unfold Frem recE
  refine continuous_finsetSum _ fun X _ => ?_
  by_cases hX : ν X = 0
  · simp only [hX, zero_mul]; exact continuous_const
  have hX' : μ X ≠ 0 := fun h => hX (hs X h)
  refine continuous_const.mul (continuous_finsetSum _ fun S _ => continuous_const.mul
    (continuous_finsetSum _ fun E _ => ?_))
  refine Continuous.mul (f := fun r => bern (1 - Real.exp (-r)) univ E)
    (g := fun r => kl (post ν r (obs X S E)) (post μ r (obs X S E))) ?_ ?_
  · unfold bern
    refine continuous_finsetProd _ fun v _ => ?_
    split_ifs <;> fun_prop
  · have hY := compat_obs X S E
    have c1 := continuous_mass ν (obs X S E)
    have c2 := continuous_mass μ (obs X S E)
    have p1 := mass_pos hν hX hY
    have p2 := mass_pos hμ hX' hY
    unfold kl
    refine continuous_finsetSum _ fun Z _ => ?_
    simp only [post_eq]
    by_cases hZ : ν Z = 0
    · simp only [hZ, zero_mul, zero_div]; exact continuous_const
    by_cases hc : Compat (obs X S E) Z
    · have hZ' : μ Z ≠ 0 := fun h => hZ (hs Z h)
      have hl : ∀ r, lik r (obs X S E) Z ≠ 0 := fun r => by
        rw [lik, ite_eq_left hc]; exact Real.exp_ne_zero _
      have k1 : Continuous fun r => ν Z * lik r (obs X S E) Z / mass ν r (obs X S E) :=
        (continuous_const.mul (continuous_lik _ Z)).div c1 fun r => (p1 r).ne'
      have k2 : Continuous fun r => μ Z * lik r (obs X S E) Z / mass μ r (obs X S E) :=
        (continuous_const.mul (continuous_lik _ Z)).div c2 fun r => (p2 r).ne'
      have n1 : ∀ r, ν Z * lik r (obs X S E) Z / mass ν r (obs X S E) ≠ 0 := fun r =>
        div_ne_zero (mul_ne_zero hZ (hl r)) (p1 r).ne'
      have n2 : ∀ r, μ Z * lik r (obs X S E) Z / mass μ r (obs X S E) ≠ 0 := fun r =>
        div_ne_zero (mul_ne_zero hZ' (hl r)) (p2 r).ne'
      exact k1.mul ((k1.div k2 n2).log fun r => div_ne_zero (n1 r) (n2 r))
    · have hl : ∀ r, lik r (obs X S E) Z = 0 := fun r => by rw [lik, ite_eq_right hc]
      simp only [hl, mul_zero, zero_div, zero_mul]; exact continuous_const

theorem sum_bern_zero (f : Finset V → ℝ) : ∑ S : Finset V, bern 0 univ S * f S = f ∅ := by
  rw [Finset.sum_eq_single ∅]
  · simp [bern]
  · intro S _ hS
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.1 hS
    rw [bern, Finset.prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem Frem_zero {ν μ : (V → Bool) → ℝ} (hν : IsLaw ν) (hμ : IsLaw μ) :
    Frem ν μ 0 0 = kl ν μ := by
  have hp : ∀ {p : (V → Bool) → ℝ}, IsLaw p → ∀ X, post p 0 (obs X ∅ ∅) = p := by
    intro p hp X
    have hl : ∀ Z, lik 0 (obs X ∅ ∅) Z = 1 := fun Z => by simp [lik, Compat, obs]
    funext Z
    simp [post, gibbs, hl, hp.sum_eq_one]
  unfold Frem recE
  simp only [neg_zero, Real.exp_zero, sub_self, sum_bern_zero, hp hν, hp hμ]
  rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Growth of a function with `-F' ≤ K F`. -/
theorem le_exp_mul {F : ℝ → ℝ} {K s : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn F (Set.Icc 0 s))
    (hd : ∀ u, 0 < u → u < s → ∃ D, HasDerivAt F D u ∧ -D ≤ K * F u) :
    F 0 ≤ Real.exp (K * s) * F s := by
  have hm : MonotoneOn (fun u => Real.exp (K * u) * F u) (Set.Icc 0 s) := by
    have hd' : ∀ u, 0 < u → u < s → ∃ D, HasDerivAt (fun u => Real.exp (K * u) * F u) D u ∧
        0 ≤ D := by
      intro u h0 h1
      obtain ⟨D, hD, hle⟩ := hd u h0 h1
      have he := ((hasDerivAt_id u).const_mul K).exp
      refine ⟨_, he.mul hD, ?_⟩
      have := mul_nonneg (Real.exp_pos (K * u)).le (by linarith : 0 ≤ K * F u + D)
      simp only [id, mul_one]
      linarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
    · exact ContinuousOn.mul (by fun_prop) hc
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨D, hD, _⟩ := hd' u hu.1 hu.2
      exact hD.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨D, hD, h⟩ := hd' u hu.1 hu.2
      rw [hD.deriv]; exact h
  simpa using hm (Set.left_mem_Icc.2 hs) (Set.right_mem_Icc.2 hs) hs

/-! ## The size of the critical activity -/

theorem succ_mul_lamC_le {d : ℕ} (hd : 2 ≤ d) : ((d + 1 : ℕ) : ℝ) * lamC d ≤ 3 / 2 * Real.exp 3 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have e : (d : ℝ) * lamC d = (1 / ((d : ℝ) - 1) + 1) ^ (d + 1) := by
    have : 1 / ((d : ℝ) - 1) + 1 = d / ((d : ℝ) - 1) := by field_simp; ring
    rw [this, div_pow, lamC, pow_succ (d : ℝ)]; ring
  have h2 : (d : ℝ) * lamC d ≤ Real.exp 3 := by
    rw [e]
    calc (1 / ((d : ℝ) - 1) + 1) ^ (d + 1) ≤ Real.exp (1 / ((d : ℝ) - 1)) ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (((d + 1 : ℕ) : ℝ) * (1 / ((d : ℝ) - 1))) := by rw [Real.exp_natCast_mul]
      _ ≤ Real.exp 3 := by
          rw [Real.exp_le_exp, mul_one_div, div_le_iff₀ h1]; push_cast; linarith
  have h3 := ent_lamC_pos hd
  push_cast
  nlinarith

theorem small_at_five {d : ℕ} (hd : 2 ≤ d) :
    ((d + 1 : ℕ) : ℝ) * (lamC d * Real.exp (-5)) ≤ 1 / 4 := by
  have h1 := mul_le_mul_of_nonneg_right (succ_mul_lamC_le hd) (Real.exp_pos (-5)).le
  have h2 : Real.exp 3 * Real.exp (-5) = (Real.exp 2)⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; norm_num
  have h3 : 6 ≤ Real.exp 2 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have h4 : (Real.exp 2)⁻¹ ≤ 1 / 6 := by rw [inv_eq_one_div]; gcongr
  calc _ = ((d + 1 : ℕ) : ℝ) * lamC d * Real.exp (-5) := by ring
    _ ≤ 3 / 2 * Real.exp 3 * Real.exp (-5) := h1
    _ = 3 / 2 * (Real.exp 2)⁻¹ := by rw [mul_assoc, h2]
    _ ≤ 1 / 4 := by linarith

/-- **Lemma 5.3.** -/
theorem subcriticalDissipation (h₁ : WeightedSplit) (h₂ : ReportDerivative)
    (h₃ : PosteriorBridge) (h₄ : DataProcessing) : SubcriticalDissipation := by
  obtain ⟨_, C, _, hC, h₁⟩ := h₁
  intro r₀ hr₀ hr₁
  refine ⟨Real.exp (C / r₀ * 5) * 689, by positivity, ?_⟩
  intro V _ _ G d ℓ ν hS hν
  have hℓ := hS.nonneg
  have hμ := hc_isLaw G hℓ
  have hac := hν.ac hℓ
  have hS1 : Sys G d ℓ 1 := hS.weaken (Real.exp_le_one_iff.2 (by linarith))
  have hsub : SubLaw (hc G ℓ) ν := ⟨hν.toIsLaw, hac⟩
  have hdecay : kl ν (hc G ℓ) ≤ Real.exp (C / r₀ * 5) * Frem ν (hc G ℓ) 0 5 := by
    have h := le_exp_mul (F := fun u => Frem ν (hc G ℓ) 0 u) (K := C / r₀) (s := 5) (by norm_num)
      (continuous_Frem hν.nonneg hμ.nonneg hac 0).continuousOn (fun u hu _ => by
        refine ⟨_, h₂ V ν (hc G ℓ) hμ hsub 0 u le_rfl zero_le_one hu, ?_⟩
        rw [neg_neg, Frem, ← recE_mul]
        refine recE_mono hν.nonneg le_rfl zero_le_one hu.le fun X S E hX => ?_
        have hb := bridge_of h₃ hS1 hν hu.le X S E hX
        have hSa : Sys G d (act G ℓ u (obs X S E)) (Real.exp (-r₀)) :=
          (act_sys (r := u) hS (obs X S E)).weaken
            (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)))
        have h := (h₁ V G d _ _ r₀ hr₀ hr₁ hSa hb.sub).2.2
        rw [hb.kl_eq] at h
        exact hb.report_le.trans h)
    simpa only [Frem_zero hν.toIsLaw hμ] using h
  have hend : Frem ν (hc G ℓ) 0 5 ≤ 689 * diss (hcW G ℓ) ν := by
    refine Frem_le_of_diss h₃ h₄ hS1 hν le_rfl zero_le_one (by norm_num) (by norm_num)
      fun Y ξ hξ => ?_
    have hSa := act_sys (r := 5) hS1 Y
    refine smallDissipation G hSa.nonneg (D := d + 1) (M := lamC d * Real.exp (-5))
      (fun v => ?_) (by omega) hS.degree_le (small_at_five hS.two_le) hξ
    have := hSa.le v
    linarith [mul_comm (lamC d) (Real.exp (-5))]
  calc kl ν (hc G ℓ) ≤ Real.exp (C / r₀ * 5) * Frem ν (hc G ℓ) 0 5 := hdecay
    _ ≤ Real.exp (C / r₀ * 5) * (689 * diss (hcW G ℓ) ν) :=
        mul_le_mul_of_nonneg_left hend (Real.exp_pos _).le
    _ = _ := by ring

end CriticalMixing.HardCoreUpper
