import CriticalMixing.Core.IsingReduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The critical hard-core model: from the three interfaces to the mixing time

The entropy of a point mass is at most `3 n log n`. Above `N = 1 + n/(Δ-1)` the dissipation estimate
gives geometric decay at rate `c/n`, which costs `O(n log n)` steps, and below `N` it gives the
`D^{3/2}` recursion, which costs `O(n √N)` steps.
-/

noncomputable section

open scoped ENNReal

namespace CriticalMixing

theorem isWeight_hardCore {V : Type*} [Fintype V] [DecidableEq V] {lam : ℝ} (hl : 0 < lam) (G : SimpleGraph V) :
    IsWeight (hardCoreWeight lam G) where
  nonneg σ := by unfold hardCoreWeight; split_ifs <;> positivity
  pos := by
    refine Finset.sum_pos' (fun σ _ => by unfold hardCoreWeight; split_ifs <;> positivity)
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    simp [hardCoreWeight]

theorem lambdaC_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    lambdaC Δ = (1 + 1 / ((Δ : ℝ) - 2)) ^ (Δ - 1) / ((Δ : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : 0 < (Δ : ℝ) - 2 := by linarith
  have e : (1 + 1 / ((Δ : ℝ) - 2)) = ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) := by field_simp; ring
  rw [lambdaC, e, div_pow, div_div, ← pow_succ, Nat.sub_add_cancel (by omega)]

theorem lambdaC_lower {Δ : ℕ} (hΔ : 3 ≤ Δ) : 1 / (Δ : ℝ) ≤ lambdaC Δ := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : 0 < (Δ : ℝ) - 2 := by linarith
  rw [lambdaC_eq hΔ]
  refine div_le_div₀ (by positivity) (one_le_pow₀ ?_) hd (by linarith)
  have : 0 ≤ 1 / ((Δ : ℝ) - 2) := by positivity
  linarith

theorem lambdaC_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) : 0 < lambdaC Δ :=
  lt_of_lt_of_le (by have : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
                     positivity) (lambdaC_lower hΔ)

theorem lambdaC_upper {Δ : ℕ} (hΔ : 3 ≤ Δ) : lambdaC Δ ≤ 8 / ((Δ : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd : 1 ≤ (Δ : ℝ) - 2 := by linarith
  have hd0 : 0 < (Δ : ℝ) - 2 := by linarith
  rw [lambdaC_eq hΔ]
  refine div_le_div_of_nonneg_right ?_ hd0.le
  have h1 : 1 + 1 / ((Δ : ℝ) - 2) ≤ Real.exp (1 / ((Δ : ℝ) - 2)) := by
    linarith [Real.add_one_le_exp (1 / ((Δ : ℝ) - 2))]
  have h2 : (1 + 1 / ((Δ : ℝ) - 2)) ^ (Δ - 1) ≤ Real.exp 2 := by
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_sub (by omega), mul_one_div, div_le_iff₀ hd0]
    push_cast; linarith
  refine h2.trans ?_
  have h4 := Real.exp_one_lt_d9
  have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h5]
  nlinarith [Real.exp_pos 1]

theorem lambdaC_le {Δ : ℕ} (hΔ : 3 ≤ Δ) : lambdaC Δ ≤ 8 := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  refine (lambdaC_upper hΔ).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

theorem one_le_log {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log n := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- The relative entropy of a feasible point mass is at most `3 n log n`. -/
theorem kl_start_le {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) (G : SimpleGraph (Fin n))
    {σ : Fin n → Bool} (hσ : hardCoreWeight (lambdaC Δ) G σ ≠ 0) :
    kl (Pi.single σ 1) (gibbs (hardCoreWeight (lambdaC Δ) G)) ≤ 3 * (n * Real.log n) := by
  have hl := lambdaC_pos hΔ
  have hw := isWeight_hardCore hl G
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hcard : ∀ τ : Fin n → Bool, (Finset.univ.filter fun v => τ v = true).card ≤ n := fun τ =>
    (Finset.card_le_univ _).trans (by simp)
  have hlow : (1 / (n : ℝ)) ^ n ≤ hardCoreWeight (lambdaC Δ) G σ := by
    unfold hardCoreWeight at hσ ⊢
    split_ifs at hσ ⊢ with h
    · have h1 : 1 / (n : ℝ) ≤ lambdaC Δ := by
        refine le_trans ?_ (lambdaC_lower hΔ)
        have h3 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
        exact one_div_le_one_div_of_le h3 (by exact_mod_cast hn.le)
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 _)
      refine pow_le_pow_of_le_one (by positivity) ?_ (hcard σ)
      rw [div_le_one hn0]; linarith
    · exact absurd rfl hσ
  have hup : ∑ τ, hardCoreWeight (lambdaC Δ) G τ ≤ 16 ^ n := by
    have h1 : ∀ τ ∈ Finset.univ, hardCoreWeight (lambdaC Δ) G τ ≤ 8 ^ n := by
      intro τ _
      unfold hardCoreWeight
      split_ifs
      · exact (pow_le_pow_left₀ hl.le (lambdaC_le hΔ) _).trans
          (pow_le_pow_right₀ (by norm_num) (hcard τ))
      · positivity
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  have hσ0 : 0 < hardCoreWeight (lambdaC Δ) G σ := lt_of_le_of_ne (hw.nonneg σ) (Ne.symm hσ)
  rw [kl_single]
  have h2 : (∑ τ, hardCoreWeight (lambdaC Δ) G τ) / hardCoreWeight (lambdaC Δ) G σ ≤
      (16 * n) ^ n := by
    rw [div_le_iff₀ hσ0]
    calc ∑ τ, hardCoreWeight (lambdaC Δ) G τ ≤ 16 ^ n := hup
      _ = (16 * n) ^ n * (1 / (n : ℝ)) ^ n := by
        rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  refine (Real.log_le_log (div_pos hw.pos hσ0) h2).trans ?_
  rw [Real.log_pow, Real.log_mul (by norm_num) hn0.ne']
  have h3 : Real.log 16 ≤ 2 * Real.log n := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    push_cast
    have := Real.log_le_log (by norm_num) hn4
    linarith
  nlinarith

/-- **Upper bound for the hard-core model**, from the dissipation estimate. -/
theorem hardCore_upper {c : ℝ} (hc : 0 < c) {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n)
    (G : SimpleGraph (Fin n))
    (hd : ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      (∀ σ, hardCoreWeight (lambdaC Δ) G σ = 0 → ν σ = 0) →
      c * kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) *
          min 1 √((1 + kl ν (gibbs (hardCoreWeight (lambdaC Δ) G))) / (1 + n / ((Δ : ℝ) - 1))) ≤
        diss (hardCoreWeight (lambdaC Δ) G) ν) :
    tmix (hardCoreWeight (lambdaC Δ) G) ≤
      ENNReal.ofReal ((16 / c + 2) * (n * Real.log n + n * √((n : ℝ) / Δ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set w := hardCoreWeight (lambdaC Δ) G with hwdef
  have hw : IsWeight w := isWeight_hardCore (lambdaC_pos hΔ) G
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hlog := one_le_log (by omega : 4 ≤ n)
  set N : ℝ := 1 + n / ((Δ : ℝ) - 1) with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ (n : ℝ) / ((Δ : ℝ) - 1) := div_nonneg hn0.le (by linarith)
    linarith
  -- the two phase lengths
  set k₁ : ℕ := ⌈3 / c * (n * Real.log n)⌉₊ with hk₁
  set k₂ : ℕ := ⌈8 / c * (n * √N)⌉₊ with hk₂
  have hmix : ∀ σ, 0 < w σ → tv ((glauber w ^ (k₁ + k₂)) σ) (gibbs w) ≤ 1 / 4 := by
    intro σ hσ
    have hrow := suppLaw_row hw hσ.ne'
    refine tv_gibbs_le hw (hrow _) ?_
    refine small_of_rec_min (r := c / n) (by positivity) hN1
      (D := fun k => kl ((glauber w ^ k) σ) (gibbs w)) (fun k => kl_gibbs_nonneg hw (hrow k))
      (fun k => ?_) ?_ (le_trans (le_of_eq ?_) (Nat.le_ceil _))
    · rw [row_succ]
      refine (kl_step hw (hrow k)).trans ?_
      have h1 := div_le_div_of_nonneg_right (hd _ (hrow k).toIsLaw (hrow k).supp) hn0.le
      rw [Fintype.card_fin]
      have e : ∀ x y : ℝ, c / n * (x * y) = c * x * y / n := fun x y => by ring
      rw [e]
      linarith
    · rw [row_zero]
      have h1 := kl_start_le hΔ hn G hσ.ne'
      have h2 : Real.exp (-(c / n * k₁)) ≤ ((n : ℝ) ^ 3)⁻¹ := by
        have h3 : 3 * Real.log n ≤ c / n * k₁ := by
          have := mul_le_mul_of_nonneg_left (Nat.le_ceil (3 / c * (n * Real.log n)))
            (by positivity : 0 ≤ c / n)
          refine le_trans (le_of_eq ?_) this
          field_simp
        rw [← Real.exp_log (by positivity : 0 < ((n : ℝ) ^ 3)⁻¹), Real.log_inv, Real.log_pow]
        refine Real.exp_le_exp.2 ?_
        push_cast; linarith
      have h4 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
      have h5 : kl (Pi.single σ 1) (gibbs w) ≤ (n : ℝ) ^ 3 := by
        refine h1.trans ?_
        nlinarith [mul_le_mul_of_nonneg_left h4 hn0.le, sq_nonneg (n : ℝ)]
      calc kl (Pi.single σ 1) (gibbs w) * Real.exp (-(c / n * k₁))
          ≤ (n : ℝ) ^ 3 * ((n : ℝ) ^ 3)⁻¹ :=
            mul_le_mul h5 h2 (Real.exp_pos _).le (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    · field_simp
  refine (tmix_le _ hmix).trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc1 : (k₁ : ℝ) ≤ 3 / c * (n * Real.log n) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hc2 : (k₂ : ℝ) ≤ 8 / c * (n * √N) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set s := √((n : ℝ) / Δ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsN : √N ≤ 1 + 2 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have e := Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / Δ)
    have h1 : (n : ℝ) / ((Δ : ℝ) - 1) ≤ 2 * (n / Δ) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rw [← hs] at e
    nlinarith
  have hnL : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have hcpos : 0 < 8 / c := by positivity
  have h1 : 8 / c * (n * √N) ≤ 8 / c * (n * Real.log n + 2 * (n * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    have := mul_le_mul_of_nonneg_left hsN hn0.le
    linarith
  have h2 : 0 ≤ (n : ℝ) * s := by positivity
  have h3 : 0 ≤ 1 / c * (n * Real.log n) := by positivity
  have e1 : 3 / c * (n * Real.log n) = 3 * (1 / c * (n * Real.log n)) := by ring
  have e2 : 8 / c * (n * Real.log n + 2 * (n * s)) =
      8 * (1 / c * (n * Real.log n)) + 16 * (1 / c * (n * s)) := by ring
  have e3 : (16 / c + 2) * (n * Real.log n + n * s) = 16 * (1 / c * (n * Real.log n)) +
      16 * (1 / c * (n * s)) + 2 * (n * Real.log n) + 2 * (n * s) := by ring
  push_cast
  rw [e3]
  linarith

/-- **Reduction for the hard-core model.** -/
theorem hardCoreMixing_of : HardCoreDissipation → HardCoreSlow → HardCoreCoupon →
    HardCoreMixing := by
  rintro ⟨c, hc, hd⟩ ⟨c', hc', hs⟩ ⟨c'', hc'', hp⟩
  refine ⟨min (c' / 4) (c'' / 2), 16 / c + 2, by positivity, by positivity,
    fun n Δ hΔ hn => ⟨?_, iSup₂_le fun G hG => hardCore_upper hc hΔ hn G (hd n Δ hΔ hn G hG.le)⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlog := one_le_log (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hm1 := min_le_left (c' / 4) (c'' / 2)
  have hm2 := min_le_right (c' / 4) (c'' / 2)
  set s := √((n : ℝ) / Δ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : 0 ≤ (n : ℝ) * Real.log n + n * s := by positivity
  rcases le_total (n : ℝ) (Δ * Real.log n ^ 2) with h | h
  · obtain ⟨G, hG, hR⟩ := hp n Δ hΔ hn h
    have h5 := tmix_le_worstMix (hardCoreWeight (lambdaC Δ)) hG
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hR.trans h5)
    have h1 : s ≤ Real.log n := by
      rw [hsdef, Real.sqrt_le_left (by linarith), div_le_iff₀ hΔ0]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 := mul_le_mul_of_nonneg_right hm2 hsum
    have h4 := mul_le_mul_of_nonneg_left h2 hc''.le
    linarith
  · obtain ⟨G, hG, f, hf, hR⟩ := hs n Δ hΔ hn
    have h5 := le_tmix_of_slow (isWeight_hardCore (lambdaC_pos hΔ) G) hf hR
    have h6 := tmix_le_worstMix (hardCoreWeight (lambdaC Δ)) hG
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h5.trans h6)
    have h1 : Real.log n ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hΔ0]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 := mul_le_mul_of_nonneg_right hm1 hsum
    have h4 := mul_le_mul_of_nonneg_left h2 hc'.le
    linarith

end CriticalMixing
