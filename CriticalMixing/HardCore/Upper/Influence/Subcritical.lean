import CriticalMixing.HardCore.Upper.Influence.Walk

/-!
# Subcritical decay: Lemma 4.4(i)

* `step_mass_le`: at activities at most `e^{-r/2} λ_c` the row sum of `K` is at most `1 - c r / 8`.
* `Z_exp_le`: `Z_j ≤ e^{-c r j / 8}` at nontop queries; `sum_Z_le` sums this.
* `xQ_mul_Phi`: `√(d p) Φ_k(Q) = ∑_{j < k} Zg √(d p) j Q`, the second identity in (4.10).
* `subcriticalInfluence`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → ℝ} {d : ℕ}
  {Ω : V → Ord V → ℝ} {c r : ℝ}

/-! ## The scaled marginal -/

/-- `x = √(d p)`. -/
def xQ (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (Q : St V) : ℝ := √(d * pr G ℓ Q)

theorem xQ_nonneg (Q : St V) : 0 ≤ xQ G d ℓ Q := Real.sqrt_nonneg _

theorem xQ_sq (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : xQ G d ℓ Q ^ 2 = d * pr G ℓ Q :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (pr_nonneg hℓ Q))

theorem xQ_le (hW : WeitzRecursion) (hS : Sys G d ℓ 1) (Q : St V) : xQ G d ℓ Q ≤ 4 := by
  rw [xQ, show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ?_
  have := d_mul_pr_le hW hS Q
  linarith

theorem xQ_dead {Q : St V} (h : ¬Live ℓ Q) : xQ G d ℓ Q = 0 := by
  rw [xQ, pr_dead h, mul_zero, Real.sqrt_zero]

/-- `K = √(p p')`, so `√(d p) p' = K √(d p')`. -/
theorem xQ_mul_pr (hℓ : ∀ v, 0 ≤ ℓ v) (Q Q' : St V) :
    xQ G d ℓ Q * pr G ℓ Q' = Kc G ℓ Q Q' * xQ G d ℓ Q' := by
  have h1 := pr_nonneg (G := G) hℓ Q
  have h2 := pr_nonneg (G := G) hℓ Q'
  rw [xQ, xQ, Kc, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_mul h1]
  nth_rewrite 1 [← Real.mul_self_sqrt h2]
  ring

/-- The expansion of `Φ` along paths, the second identity in (4.10). -/
theorem xQ_mul_Phi (hℓ : ∀ v, 0 ≤ ℓ v) : ∀ (k : ℕ) (Q : St V),
    xQ G d ℓ Q * Phi G Ω ℓ k Q = ∑ j ∈ range k, Zg G Ω ℓ (xQ G d ℓ) j Q
  | 0, Q => by simp [Phi]
  | k + 1, Q => by
    by_cases hl : Live ℓ Q
    · rw [Finset.sum_range_succ', Phi, ite_eq_left hl, show Zg G Ω ℓ (xQ G d ℓ) 0 Q = xQ G d ℓ Q by
        rw [Zg, ite_eq_left hl], mul_add, mul_one, add_comm]
      congr 1
      simp only [Zg]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      congr 1
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← xQ_mul_Phi hℓ k, ← mul_assoc, ← mul_assoc, xQ_mul_pr hℓ]
    · rw [xQ_dead hl, zero_mul, Finset.sum_eq_zero fun j _ => Zg_dead hl j]

theorem Phi_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (hΩ : IsOrd Ω) : ∀ (k : ℕ) (Q : St V), 0 ≤ Phi G Ω ℓ k Q
  | 0, _ => le_rfl
  | k + 1, Q => by
    rw [Phi]
    split_ifs
    · exact add_nonneg zero_le_one (ord_sum_nonneg hΩ _ fun ρ => Finset.sum_nonneg fun u _ =>
        mul_nonneg (pr_nonneg hℓ _) (Phi_nonneg hℓ hΩ k _))
    · exact le_rfl

theorem Phi_succ_slots (k : ℕ) {Q : St V} (hl : Live ℓ Q) : Phi G Ω ℓ (k + 1) Q =
    1 + ∑ ρ, Ω Q.2 ρ * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u) := by
  rw [Phi, ite_eq_left hl]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [sum_slots Q _ fun u hu => by rw [pr_dead (child_dead hu), zero_mul]]

/-! ## Decay of the derivative mass -/

theorem half_le_one_sub_exp {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y / 2 ≤ 1 - Real.exp (-y) := by
  have h2 : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
  have h3 : (1 + y)⁻¹ ≤ 1 - y / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- The row sum of `K` at activities at most `e^{-r/2} λ_c`. -/
theorem step_mass_le (hc : 0 ≤ c) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hS : Sys G d ℓ (Real.exp (-r / 2)))
    {ρ : Ord V} {Q : St V} (h : StepFacts G d ℓ c ρ Q) :
    ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) ≤ 1 - c / 8 * r := by
  have hlam := lamC_pos hS.two_le
  have h2 : ℓ Q.2 / lamC d ≤ Real.exp (-r / 2) := (div_le_iff₀ hlam).2 (hS.le _)
  have h3 := half_le_one_sub_exp (y := r / 2) (by linarith) (by linarith)
  rw [← neg_div] at h3
  have h4 := h.deficit.trans h.compare
  have h5 : c * (r / 4) ≤ c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d * pr G ℓ Q - 1)]) hc
  linarith

theorem Sys.sub (h0 : 0 ≤ r) (hS : Sys G d ℓ (Real.exp (-r / 2))) : Sys G d ℓ 1 :=
  hS.mono (Real.exp_le_one_iff.2 (by linarith))

theorem Z_exp_le (hc : 0 ≤ c) (h0 : 0 ≤ r) (h1 : r ≤ 1) (hS : Sys G d ℓ (Real.exp (-r / 2)))
    (hΩ : IsOrd Ω) (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) :
    ∀ (j : ℕ) (Q : St V), Nontop G Q → Z G Ω ℓ j Q ≤ Real.exp (-(c / 8) * r * j)
  | 0, Q, _ => by simpa using Z_zero_le_one (G := G) (Ω := Ω) (ℓ := ℓ) Q
  | j + 1, Q, hQ => by
    rw [Z, Zg_succ_slots]
    refine ord_sum_le hΩ _ fun ρ => ?_
    calc _ ≤ ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * Real.exp (-(c / 8) * r * j) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            (Z_exp_le hc h0 h1 hS hΩ hF j _ (child_nontop (Finset.mem_filter.1 hu).1))
            (Kc_nonneg _ _)
      _ = (∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u)) * Real.exp (-(c / 8) * r * j) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (-(c / 8) * r) * Real.exp (-(c / 8) * r * j) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h2 := step_mass_le hc h0 h1 hS (hF ρ Q hQ)
          have h3 := Real.add_one_le_exp (-(c / 8) * r)
          linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Partial sums of a geometric series with ratio `e^{-y}`. -/
theorem sum_exp_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) (N : ℕ) :
    ∑ j ∈ range N, Real.exp (-y * j) ≤ 2 / y := by
  have h2 := half_le_one_sub_exp h0.le h1
  have e : ∀ j : ℕ, Real.exp (-y * j) = Real.exp (-y) ^ j := fun j => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  simp only [e]
  have h3 : (∑ j ∈ range N, Real.exp (-y) ^ j) * (1 - Real.exp (-y)) ≤ 1 := by
    rw [geom_sum_mul_neg]
    linarith [pow_pos (Real.exp_pos (-y)) N]
  have h4 : 0 ≤ ∑ j ∈ range N, Real.exp (-y) ^ j :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
  rw [le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem sum_Z_le (hc : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < r) (h1 : r ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-r / 2))) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {Q : St V} (hQ : Nontop G Q) (N : ℕ) :
    ∑ j ∈ range N, Z G Ω ℓ j Q ≤ 2 / (c / 8 * r) := by
  have h2 : c / 8 * r ≤ 1 := by nlinarith
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_exp_le (by positivity) h2 N)
  refine (Z_exp_le hc.le h0.le h1 hS hΩ hF j Q hQ).trans (le_of_eq ?_)
  congr 1; ring

/-! ## Lemma 4.4(i) -/

/-- `√(d p) Φ ≤ C / r` at nontop queries. -/
theorem xQ_mul_Phi_le (hW : WeitzRecursion) (hc : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < r) (h1 : r ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-r / 2))) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {Q : St V} (hQ : Nontop G Q) (k : ℕ) :
    xQ G d ℓ Q * Phi G Ω ℓ k Q ≤ 64 / (c * r) := by
  have hS1 := Sys.sub h0.le hS
  rw [xQ_mul_Phi hS.nonneg]
  calc ∑ j ∈ range k, Zg G Ω ℓ (xQ G d ℓ) j Q
      ≤ ∑ j ∈ range k, 4 * Z G Ω ℓ j Q := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Z, ← Zg_smul]
        exact Zg_mono hΩ (fun Q' _ _ => by simpa using xQ_le hW hS1 Q') j Q hQ
    _ = 4 * ∑ j ∈ range k, Z G Ω ℓ j Q := by rw [Finset.mul_sum]
    _ ≤ 4 * (2 / (c / 8 * r)) := by
        have := sum_Z_le hc hc1 h0 h1 hS hΩ hF hQ k
        gcongr
    _ = 64 / (c * r) := by field_simp; norm_num

theorem Phi_le (hW : WeitzRecursion) (hc : 0 < c) (hc1 : c ≤ 1) (h0 : 0 < r) (h1 : r ≤ 1)
    (hS : Sys G d ℓ (Real.exp (-r / 2))) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (Q : St V) (k : ℕ) :
    Phi G Ω ℓ k Q ≤ 400 / c / r := by
  have hS1 := Sys.sub h0.le hS
  have hcr : 0 < c * r := mul_pos hc h0
  have hcr1 : c * r ≤ 1 := (mul_le_of_le_one_left h0.le hc1).trans h1
  have hbig : 1 ≤ 1 / (c * r) := by rw [le_div_iff₀ hcr]; linarith
  rw [div_div]
  cases k with
  | zero => exact div_nonneg (by norm_num) hcr.le
  | succ k =>
    by_cases hl : Live ℓ Q
    swap
    · rw [Phi, ite_eq_right hl]; exact div_nonneg (by norm_num) hcr.le
    rw [Phi_succ_slots k hl]
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast hS.two_le
    have h2 : ∀ ρ, ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u) ≤
        384 / (c * r) := by
      intro ρ
      have h3 : ∀ u ∈ slots G Q, pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u) ≤
          256 / (c * r) / d := by
        intro u hu
        have hu' : Nontop G (child G ρ Q u) := child_nontop (Finset.mem_filter.1 hu).1
        rw [le_div_iff₀ (by linarith)]
        have h4 := xQ_mul_Phi_le hW hc hc1 h0 h1 hS hΩ hF hu' k
        have h5 := xQ_le hW hS1 (child G ρ Q u)
        calc _ = xQ G d ℓ (child G ρ Q u) *
              (xQ G d ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u)) := by
              rw [← mul_assoc, ← sq, xQ_sq hS.nonneg]; ring
          _ ≤ 4 * (64 / (c * r)) := mul_le_mul h5 h4
              (mul_nonneg (xQ_nonneg _) (Phi_nonneg hS.nonneg hΩ _ _)) (by norm_num)
          _ = _ := by ring
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h6 : ((slots G Q).card : ℝ) ≤ d + 1 := by exact_mod_cast card_slots_le hS.degree_le Q
      calc _ ≤ ((d : ℝ) + 1) * (256 / (c * r) / d) := by gcongr
        _ = (d + 1) / d * (256 / (c * r)) := by ring
        _ ≤ 3 / 2 * (256 / (c * r)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]; linarith
        _ = _ := by ring
    have h7 := ord_sum_le hΩ Q.2 h2
    calc _ ≤ 1 / (c * r) + 384 / (c * r) := add_le_add hbig h7
      _ = 385 / (c * r) := by ring
      _ ≤ _ := by gcongr; norm_num

/-- Lemma 4.4(i). -/
theorem subcriticalInfluence (h1 : WeitzRecursion) (h2 : SquaredContraction) :
    SubcriticalInfluence := by
  obtain ⟨c, hc, hc1, hF⟩ := exists_stepFacts h1 h2
  refine ⟨c / 8, 400 / c, by positivity, by positivity, ?_⟩
  intro V _ _ G d ℓ Ω r h0 hr hS hΩ
  have hF' := hF V G d ℓ (Sys.sub h0.le hS)
  exact ⟨fun Q hQ j => Z_exp_le hc.le h0.le hr hS hΩ hF' j Q hQ, fun Q k =>
    Phi_le h1 hc hc1 h0 hr hS hΩ hF' Q k⟩

end CriticalMixing.HardCoreUpper
