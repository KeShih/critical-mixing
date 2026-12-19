import CriticalMixing.Verification.Entropy

/-! From dissipation to the upper bound for all activities. We apply the
recursion of CriticalMixing/Core/HardCoreWeak.lean to four times the entropy
to leave room in the TV budget for the exceptional states after burn-in. -/
noncomputable section
open CriticalMixing CriticalMixing.HardCoreUpper
open scoped Classical ENNReal
namespace MixingAudit
variable {n Δ : ℕ}

theorem vectorUpper : VectorUpper := by
  obtain ⟨c₀,h₀,dissipation⟩ := vector_dissipation
  set c := c₀ / 2
  have hc : 0 < c := by positivity
  refine ⟨16 / c + 7, by positivity, fun n Δ hΔ hn G hG ℓ hℓ => ?_⟩
  have hl : ∀ v, 0 ≤ ℓ v := fun v => (hℓ v).1
  have hu : ∀ v, ℓ v ≤ 8 := fun v => (hℓ v).2.trans (lambdaC_le hΔ)
  rw [vector_eq]
  let w := hcW G ℓ
  have hw := hcWeightOK G hl
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hd : ∀ ν, IsLaw ν → (∀ y, w y = 0 → ν y = 0) →
      2 * c * kl ν (gibbs w) * min 1 √(kl ν (gibbs w) / (1 + n / ((Δ : ℝ) - 1))) ≤ diss w ν := by
    intro ν hν hνs
    have hs : Sys G (Δ - 1) ℓ 1 := by
      refine ⟨by omega, fun v => ?_, hl, fun v => ?_⟩
      · rw [Nat.sub_add_cancel (by omega)]; exact (G.degree_le_maxDegree _).trans hG
      · rw [one_mul, ← lambdaC_succ, Nat.sub_add_cancel (by omega)]; exact (hℓ v).2
    have h := dissipation (Fin n) G (Δ - 1) ℓ ν hs ⟨hν, hνs⟩
    rw [show 2 * c = c₀ by unfold c; ring]
    simpa only [NN, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one,
      HardCoreUpper.hc] using h
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hlog := one_le_log (by omega : 4 ≤ n)
  set N : ℝ := 1 + n / ((Δ : ℝ) - 1) with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ (n : ℝ) / ((Δ : ℝ) - 1) := div_nonneg hn0.le (by linarith)
    linarith
  -- the two phase lengths
  set k₁ : ℕ := ⌈5 / c * (n * Real.log n)⌉₊ with hk₁
  set k₂ : ℕ := ⌈8 / c * (n * √N)⌉₊ with hk₂
  have hmix : ∀ σ, w σ ≠ 0 → Good ℓ σ →
      tv ((glauber w ^ (k₁ + k₂)) σ) (gibbs w) ≤ 1/8 := by
    intro σ hσ hg
    have hrow := suppLaw_row hw hσ
    have htv := tv_sq_le_kl (hrow (k₁ + k₂)).toIsLaw hw.gibbs_law.toIsLaw
      (fun y h => (hrow _).supp y ((gibbs_eq_zero hw).1 h))
    suffices h : 4 * kl ((glauber w ^ (k₁ + k₂)) σ) (gibbs w) ≤ 1 / 16 by
      exact le_of_sq_le_sq (by linarith) (by norm_num)
    refine small_of_rec_min_weak (r := c / n) (by positivity) hN1
      (D := fun k => 4 * kl ((glauber w ^ k) σ) (gibbs w))
      (fun k => mul_nonneg (by norm_num) (kl_gibbs_nonneg hw (hrow k)))
      (fun k => ?_) ?_ (le_trans (le_of_eq ?_) (Nat.le_ceil _))
    · rw [row_succ]
      have hstep := kl_step hw (hrow k)
      rw [Fintype.card_fin] at hstep
      have h1 := div_le_div_of_nonneg_right (hd _ (hrow k).toIsLaw (hrow k).supp) hn0.le
      have e : ∀ x y : ℝ, c / n * (4 * x * y) = 4 * (c * x * y / n) := fun x y => by ring
      have hkl := kl_gibbs_nonneg hw (hrow k)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rescale (H := kl ((glauber w ^ k) σ) (gibbs w)) (N := N)) (mul_nonneg hc.le hkl)) hn0.le
      rw [e]
      dsimp only [N] at h2 ⊢
      have e2 : ∀ x y : ℝ, c * x * (2 * y) = 2 * c * x * y := fun x y => by ring
      rw [e2] at h2
      linarith
    · rw [row_zero]
      have h1 := good_start hn4 hl hu hσ hg
      have h2 : Real.exp (-(c / n * k₁)) ≤ ((n : ℝ) ^ 5)⁻¹ := by
        have h3 : 5 * Real.log n ≤ c / n * k₁ := by
          have := mul_le_mul_of_nonneg_left (Nat.le_ceil (5 / c * (n * Real.log n)))
            (by positivity : 0 ≤ c / n)
          refine le_trans (le_of_eq ?_) this
          field_simp
        rw [← Real.exp_log (by positivity : 0 < ((n : ℝ) ^ 5)⁻¹), Real.log_inv, Real.log_pow]
        refine Real.exp_le_exp.2 ?_
        push_cast; linarith
      calc 4 * kl (Pi.single σ 1) (gibbs w) * Real.exp (-(c / n * k₁))
          ≤ (n : ℝ) ^ 5 * ((n : ℝ) ^ 5)⁻¹ :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    · field_simp
  refine ⟨valid hw, ⌈4 * ((n : ℝ) * Real.log n)⌉₊ + (k₁ + k₂), ?_, fun x hx => ?_⟩
  · rw [rate_eq]
    have hb : (⌈4 * ((n : ℝ) * Real.log n)⌉₊ : ℝ) ≤ 4 * ((n : ℝ) * Real.log n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hc1 : (k₁ : ℝ) ≤ 5 / c * (n * Real.log n) + 1 :=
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
    have e1 : 5 / c * (n * Real.log n) = 5 * (1 / c * (n * Real.log n)) := by ring
    have e2 : 8 / c * (n * Real.log n + 2 * (n * s)) =
        8 * (1 / c * (n * Real.log n)) + 16 * (1 / c * (n * s)) := by ring
    have e3 : (16 / c + 7) * (n * Real.log n + n * s) = 16 * (1 / c * (n * Real.log n)) +
        16 * (1 / c * (n * s)) + 7 * (n * Real.log n) + 7 * (n * s) := by ring
    push_cast
    rw [e3]
    linarith
  · rw [tv_eq]
    exact after_burn hn4 G hl _ hx.ne' _ hmix

end MixingAudit
