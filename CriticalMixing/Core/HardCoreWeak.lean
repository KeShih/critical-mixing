import CriticalMixing.Core.HardCoreReduction

/-!
# The hard-core reduction from a weaker dissipation estimate

`HardCoreDissipationWeak` has the rate `min 1 √(H/N)` where `HardCoreDissipation` has
`min 1 √((1+H)/N)`, with `N = 1 + n/(Δ-1)`. The two agree up to a constant for `H ≥ 1`. For `H < 1`
the weak form is the `H^{3/2}` estimate, which still reaches constant entropy in `O(n √N)` steps, so
it is enough for the mixing time.
-/

noncomputable section

open scoped ENNReal

namespace CriticalMixing

open scoped Classical in
/-- Entropy dissipation for the critical hard-core model, with `N = 1 + n / (Δ - 1)` and the rate
`min 1 √(H / N)`. -/
def HardCoreDissipationWeak : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → ∀ G : SimpleGraph (Fin n), G.maxDegree ≤ Δ →
    ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      (∀ σ, hardCoreWeight (lambdaC Δ) G σ = 0 → ν σ = 0) →
      c * kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) *
          min 1 √(kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) / (1 + n / ((Δ : ℝ) - 1))) ≤
        diss (hardCoreWeight (lambdaC Δ) G) ν

/-- The weak estimate follows from the interface statement. -/
theorem HardCoreDissipation.weak : HardCoreDissipation → HardCoreDissipationWeak := by
  rintro ⟨c, hc, hd⟩
  refine ⟨c, hc, fun n Δ hΔ hn G hG ν hν hs => le_trans ?_ (hd n Δ hΔ hn G hG ν hν hs)⟩
  have hw := isWeight_hardCore (lambdaC_pos hΔ) G
  have hH := kl_gibbs_nonneg hw ⟨hν, hs⟩
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hN : 0 ≤ 1 + (n : ℝ) / ((Δ : ℝ) - 1) := by
    have : 0 ≤ (n : ℝ) / ((Δ : ℝ) - 1) := div_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  refine mul_le_mul_of_nonneg_left (min_le_min le_rfl (Real.sqrt_le_sqrt ?_))
    (mul_nonneg hc.le hH)
  exact div_le_div_of_nonneg_right (by linarith) hN

/-- The two phases of the hard-core recursion, with rate `min 1 √(D/N)`: geometric decay above `N`,
then `D^{3/2}` below. Adapted from `small_of_rec_min`. -/
theorem small_of_rec_min_weak {r N : ℝ} (hr : 0 < r) (hN : 1 ≤ N) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (h : ∀ k, D (k + 1) ≤ D k - r * (D k * min 1 √(D k / N))) {k₁ k₂ : ℕ}
    (h1 : D 0 * Real.exp (-(r * k₁)) ≤ 1) (h2 : 8 * √N / r ≤ k₂) : D (k₁ + k₂) ≤ 1 / 16 := by
  have hN0 : 0 < N := by linarith
  have hanti : ∀ k, D (k + 1) ≤ D k := fun k => by
    have : 0 ≤ r * (D k * min 1 √(D k / N)) :=
      mul_nonneg hr.le (mul_nonneg (hD k) (le_min zero_le_one (Real.sqrt_nonneg _)))
    linarith [h k]
  have hphase : ∀ k : ℕ, D k ≤ N ∨ D k ≤ D 0 * Real.exp (-(r * k)) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hk : D k ≤ N
      · exact Or.inl ((hanti k).trans hk)
      · right
        have hk' := ih.resolve_left hk
        push Not at hk
        have hm : min 1 √(D k / N) = 1 := by
          refine min_eq_left (Real.one_le_sqrt.2 ?_)
          rw [one_le_div hN0]; exact hk.le
        have h3 := h k
        rw [hm, mul_one] at h3
        have h4 := Real.add_one_le_exp (-r)
        have e : -(r * ((k + 1 : ℕ) : ℝ)) = -(r * k) + -r := by push_cast; ring
        rw [e, Real.exp_add]
        calc D (k + 1) ≤ D k * (-r + 1) := by linarith
          _ ≤ D k * Real.exp (-r) := mul_le_mul_of_nonneg_left h4 (hD k)
          _ ≤ D 0 * Real.exp (-(r * k)) * Real.exp (-r) :=
            mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le
          _ = _ := by ring
  have hstart : D k₁ ≤ N := (hphase k₁).elim id fun h' => h'.trans (h1.trans hN)
  have hle : ∀ j, D (k₁ + j) ≤ N := by
    intro j
    induction j with
    | zero => exact hstart
    | succ j ih => exact (hanti _).trans ih
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  refine small_of_rec (a := r / √N) (div_pos hr hsN) (D := fun j => D (k₁ + j))
    (fun j => hD _) (fun j => ?_) ?_
  · have h3 := h (k₁ + j)
    have h4 : √(D (k₁ + j)) / √N ≤ min 1 √(D (k₁ + j) / N) := by
      rw [← Real.sqrt_div (hD _)]
      exact le_min (Real.sqrt_le_iff.2
        ⟨zero_le_one, by rw [one_pow, div_le_one hN0]; exact hle j⟩) le_rfl
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (hD (k₁ + j))) hr.le
    have e : r / √N * (D (k₁ + j) * √(D (k₁ + j))) = r * (D (k₁ + j) * (√(D (k₁ + j)) / √N)) := by
      ring
    rw [e]
    exact h3.trans (by linarith)
  · rw [div_div_eq_mul_div]; exact h2

/-- **Upper bound for the hard-core model**, from the weak dissipation estimate.
Adapted from `hardCore_upper`. -/
theorem hardCore_upper_weak {c : ℝ} (hc : 0 < c) {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n)
    (G : SimpleGraph (Fin n))
    (hd : ∀ ν : (Fin n → Bool) → ℝ, IsLaw ν →
      (∀ σ, hardCoreWeight (lambdaC Δ) G σ = 0 → ν σ = 0) →
      c * kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) *
          min 1 √(kl ν (gibbs (hardCoreWeight (lambdaC Δ) G)) / (1 + n / ((Δ : ℝ) - 1))) ≤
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
    refine small_of_rec_min_weak (r := c / n) (by positivity) hN1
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

/-- **Reduction for the hard-core model**, from the weak dissipation estimate. -/
theorem hardCoreMixing_of_weak : HardCoreDissipationWeak → HardCoreSlow → HardCoreCoupon →
    HardCoreMixing := by
  rintro ⟨c, hc, hd⟩ ⟨c', hc', hs⟩ ⟨c'', hc'', hp⟩
  refine ⟨min (c' / 4) (c'' / 2), 16 / c + 2, by positivity, by positivity,
    fun n Δ hΔ hn => ⟨?_, iSup₂_le fun G hG => hardCore_upper_weak hc hΔ hn G (hd n Δ hΔ hn G hG.le)⟩⟩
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
