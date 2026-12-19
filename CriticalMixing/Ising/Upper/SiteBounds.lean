import CriticalMixing.Ising.Upper.BinaryEntropy
import CriticalMixing.Ising.Upper.LogPartition
import CriticalMixing.Ising.Upper.LocalBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Single-site divergences for fixed pins

For fixed pins and a law `ξ`, this file bounds sums of the single-spin divergences `D_i` by the total
divergence. `sum_klB_low` is the pointwise form of (2.14): its leading constant is one.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper

theorem klB_nonneg {y m : ℝ} (hy : |y| ≤ 1) (hm : |m| < 1) : 0 ≤ klB y m := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  obtain ⟨h3, h4⟩ := abs_lt.1 hm
  have key : ∀ u v : ℝ, 0 ≤ u → 0 < v → u - v ≤ u * Real.log (u / v) := by
    intro u v hu hv
    rcases hu.eq_or_lt with rfl | hu
    · simp [hv.le]
    · have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hu hv)) hu.le
      refine le_trans (le_of_eq ?_) this
      field_simp
  have e1 := key (1 + y) (1 + m) (by linarith) (by linarith)
  have e2 := key (1 - y) (1 - m) (by linarith) (by linarith)
  unfold klB; linarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A tail bound at level `ε` bounds the sum of squares. -/
theorem sum_sq_le_tail (I : Finset V) (z : V → ℝ) {ε T : ℝ}
    (hT : ∑ i with ε < |z i|, z i ^ 2 ≤ T) :
    ∑ i ∈ I, z i ^ 2 ≤ Fintype.card V * ε ^ 2 + T := by
  have h1 : ∀ i, z i ^ 2 ≤ ε ^ 2 + if ε < |z i| then z i ^ 2 else 0 := fun i => by
    split_ifs with h
    · linarith [sq_nonneg ε]
    · rw [add_zero, ← sq_abs (z i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h) 2
  calc ∑ i ∈ I, z i ^ 2 ≤ ∑ i, z i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => sq_nonneg _
    _ ≤ ∑ i, (ε ^ 2 + if ε < |z i| then z i ^ 2 else 0) := Finset.sum_le_sum fun i _ => h1 i
    _ ≤ Fintype.card V * ε ^ 2 + T := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simpa using hT

/-- A tail bound at level `ε` bounds the sum of cubes. -/
theorem sum_cube_le_tail (I : Finset V) {z : V → ℝ} (hz : ∀ i, |z i| ≤ 2) {ε T : ℝ} (hε : 0 ≤ ε)
    (hT : ∑ i with ε < |z i|, z i ^ 2 ≤ T) :
    ∑ i ∈ I, |z i| ^ 3 ≤ ε * ∑ i ∈ I, z i ^ 2 + 2 * T := by
  have h1 : ∀ i, |z i| ^ 3 ≤ ε * z i ^ 2 + 2 * if ε < |z i| then z i ^ 2 else 0 := fun i => by
    have e : |z i| ^ 3 = |z i| * z i ^ 2 := by rw [← sq_abs (z i)]; ring
    rw [e]
    split_ifs with h
    · linarith [mul_le_mul_of_nonneg_right (hz i) (sq_nonneg (z i)),
        mul_nonneg hε (sq_nonneg (z i))]
    · linarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (sq_nonneg (z i))]
  have h2 : ∑ i ∈ I, (if ε < |z i| then z i ^ 2 else 0) ≤ T := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => ?_) ?_
    · split_ifs; exacts [sq_nonneg _, le_rfl]
    · rw [← Finset.sum_filter]; exact hT
  calc ∑ i ∈ I, |z i| ^ 3 ≤ ∑ i ∈ I, (ε * z i ^ 2 + 2 * if ε < |z i| then z i ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

/-- Optimizing the dual bound over the tilt. -/
theorem quad_le {ρ E D : ℝ} (hρ : 0 < ρ) (hE : 1 ≤ E) {I : Finset V} {z v : V → ℝ}
    (hv : ∀ i ∈ I, 1 / 8 ≤ v i) (hz : ∀ i, |z i| ≤ 2)
    (h : ∀ a : V → ℝ, (∀ i, i ∉ I → a i = 0) → (∀ i, |a i| ≤ 16 * ρ) →
      ∑ i ∈ I, a i * z i - E / (2 * ρ) * ∑ i ∈ I, v i * a i ^ 2 ≤ D) :
    ∑ i ∈ I, z i ^ 2 / (2 * v i) ≤ E / ρ * D := by
  have hE0 : 0 < E := by linarith
  have h1 := h (fun i => if i ∈ I then ρ * z i / (E * v i) else 0) (fun i hi => ite_eq_right hi) ?_
  · have e1 : ∑ i ∈ I, (if i ∈ I then ρ * z i / (E * v i) else 0) * z i =
        ρ / E * (2 * ∑ i ∈ I, z i ^ 2 / (2 * v i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : 0 < v i := by linarith [hv i hi]
      rw [ite_eq_left hi]; field_simp
    have e2 : E / (2 * ρ) * ∑ i ∈ I, v i * (if i ∈ I then ρ * z i / (E * v i) else 0) ^ 2 =
        ρ / E * ∑ i ∈ I, z i ^ 2 / (2 * v i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : 0 < v i := by linarith [hv i hi]
      rw [ite_eq_left hi]; field_simp
    simp only [e1, e2] at h1
    set Q := ∑ i ∈ I, z i ^ 2 / (2 * v i)
    have h2 : ρ / E * Q ≤ D := by linarith
    calc Q = E / ρ * (ρ / E * Q) := by field_simp
      _ ≤ E / ρ * D := mul_le_mul_of_nonneg_left h2 (by positivity)
  · intro i
    split_ifs with hi
    · have hvi := hv i hi
      have hEv : 1 / 8 ≤ E * v i := by nlinarith
      rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (by linarith : 0 < E * v i),
        div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (hz i) hρ.le, mul_le_mul_of_nonneg_left hEv hρ.le]
    · simp; positivity

/-- The constant in `sum_klB_low`. -/
def lowConst (C C₁ : ℝ) : ℝ :=
  C + 48 * C₁ + 48 * C * C₁ + 4096 * (2 * ((1 + C) * (1 + 48 * C₁)) + 2 * C₁)

theorem lowConst_nonneg {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) : 0 ≤ lowConst C C₁ := by
  unfold lowConst; positivity

theorem rpow_third_le {ρ α : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : α ≤ 1 / 3) :
    (16 * ρ) ^ (1 / 3 : ℝ) ≤ 3 * ρ ^ α := by
  rw [Real.mul_rpow (by norm_num) hρ.le]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hα) (by positivity) (by norm_num)
  calc (16 : ℝ) ^ (1 / 3 : ℝ) ≤ (3 ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num

section Low

variable {Δ : ℕ} {G : SimpleGraph V} {S I : Finset V} {τ : V → Bool} {ξ : (V → Bool) → ℝ}
  {ρ α C C₁ : ℝ}

/-- The dual bound for a small tilt supported on the good sites. -/
theorem dual_quad [Interaction] (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : α ≤ 1 / 3) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hξ : IsLaw ξ) (hsupp : ∀ σ, ¬ Agree S σ τ → ξ σ = 0)
    (hv : ∀ i ∈ I, 1 / 8 ≤ 1 - smean (critLaw Δ G S τ 0) i ^ 2)
    (hmean : ∀ (a : V → ℝ) (s : ℝ), (∀ i, |a i| ≤ s) → ∀ i,
      |smean (critLaw Δ G S τ a) i - smean (critLaw Δ G S τ 0) i| ≤ C₁ * s ^ (1 / 3 : ℝ))
    (hinf : ∀ i ∈ I, ∀ a : V → ℝ, (∀ j, |a j| ≤ 16 * ρ) →
      ρ * ∑ j, |scov (critLaw Δ G S τ a) i j| ≤ (1 + C * ρ ^ α) * svar (critLaw Δ G S τ a) i)
    {a : V → ℝ} (ha0 : ∀ i, i ∉ I → a i = 0) (ha : ∀ i, |a i| ≤ 16 * ρ) :
    ∑ i ∈ I, a i * (smean ξ i - smean (critLaw Δ G S τ 0) i) -
        (1 + C * ρ ^ α) * (1 + 48 * C₁ * ρ ^ α) / (2 * ρ) *
          ∑ i ∈ I, (1 - smean (critLaw Δ G S τ 0) i ^ 2) * a i ^ 2 ≤
      kl ξ (critLaw Δ G S τ 0) := by
  set π := critLaw Δ G S τ 0 with hπ
  set x := ρ ^ α with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hρ α
  have hπl : IsLaw π := critLaw_isLaw
  set T := ∑ i ∈ I, (1 - smean π i ^ 2) * a i ^ 2 with hT
  have hvar : ∀ u ∈ Set.Icc (0 : ℝ) 1, variance (tilt π (lin a) u) (lin a) ≤
      (1 + C * x) * (1 + 48 * C₁ * x) / ρ * T := by
    intro u hu
    rw [hπ, tilt_critLaw]
    have hb : ∀ j, |u * a j| ≤ 16 * ρ := fun j => by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (ha j)
    set p := critLaw Δ G S τ fun i => u * a i with hp
    have hpl : IsLaw p := critLaw_isLaw
    have h1 := variance_lin_le hpl ha0 (R := (1 + C * x) / ρ) fun i hi => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]
      exact hinf i hi _ hb
    refine h1.trans ?_
    have h2 : ∑ i ∈ I, svar p i * a i ^ 2 ≤ (1 + 48 * C₁ * x) * T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [svar_eq hpl]
      have h3 : |smean p i - smean π i| ≤ C₁ * (3 * x) :=
        (hmean _ _ hb i).trans (mul_le_mul_of_nonneg_left (rpow_third_le hρ hρ1 hα) hC₁)
      have h4 := abs_smean_le_one hpl i
      have h5 := abs_smean_le_one hπl i
      have h6 : smean π i ^ 2 - smean p i ^ 2 ≤ 2 * |smean p i - smean π i| := by
        have e : smean π i ^ 2 - smean p i ^ 2 =
            -((smean p i - smean π i) * (smean p i + smean π i)) := by ring
        rw [e]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
      have h7 := hv i hi
      have h8 : 0 ≤ C₁ * x := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h7 h8]
    calc (1 + C * x) / ρ * ∑ i ∈ I, svar p i * a i ^ 2
        ≤ (1 + C * x) / ρ * ((1 + 48 * C₁ * x) * T) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h1 := log_mgf_le hπl hvar
  have h2 := dual_le_kl hξ hπl
    (fun σ h => hsupp σ fun h' => (pinLaw_pos h').ne' h) (lin a)
  rw [mean_lin] at h1 h2
  have e : ∑ i ∈ I, a i * (smean ξ i - smean π i) =
      ∑ i, a i * smean ξ i - ∑ i, a i * smean π i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ I)]
    · exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _ hi; rw [ha0 i hi]; ring
  have e2 : (1 + C * x) * (1 + 48 * C₁ * x) / (2 * ρ) * T =
      (1 + C * x) * (1 + 48 * C₁ * x) / ρ * T / 2 := by ring
  rw [e, e2]
  linarith

/-- The total divergence at the good sites, for fixed pins at low density. -/
theorem sum_klB_low [Interaction] (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα : α ≤ 1 / 3) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hξ : IsLaw ξ) (hsupp : ∀ σ, ¬ Agree S σ τ → ξ σ = 0)
    (hv : ∀ i ∈ I, 1 / 8 ≤ 1 - smean (critLaw Δ G S τ 0) i ^ 2)
    (htail : ∀ ε : ℝ, 0 < ε → ∑ i with ε < |smean ξ i - smean (critLaw Δ G S τ 0) i|,
      (smean ξ i - smean (critLaw Δ G S τ 0) i) ^ 2 ≤ C₁ * kl ξ (critLaw Δ G S τ 0) / ε ^ 2)
    (hmean : ∀ (a : V → ℝ) (s : ℝ), (∀ i, |a i| ≤ s) → ∀ i,
      |smean (critLaw Δ G S τ a) i - smean (critLaw Δ G S τ 0) i| ≤ C₁ * s ^ (1 / 3 : ℝ))
    (hinf : ∀ i ∈ I, ∀ a : V → ℝ, (∀ j, |a j| ≤ 16 * ρ) →
      ρ * ∑ j, |scov (critLaw Δ G S τ a) i j| ≤ (1 + C * ρ ^ α) * svar (critLaw Δ G S τ a) i) :
    ∑ i ∈ I, klB (smean ξ i) (smean (critLaw Δ G S τ 0) i) ≤
      (1 + lowConst C C₁ * ρ ^ α) / ρ * kl ξ (critLaw Δ G S τ 0) := by
  set π := critLaw Δ G S τ 0 with hπ
  set x := ρ ^ α with hx
  set D := kl ξ π with hD
  have hx0 : 0 < x := Real.rpow_pos_of_pos hρ α
  have hx1 : x ≤ 1 := Real.rpow_le_one hρ.le hρ1 hα0.le
  set y := ρ ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hρ _
  have hyx : y ≤ x := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hα
  have hy3 : y ^ 3 = ρ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hπl : IsLaw π := critLaw_isLaw
  have hD0 : 0 ≤ D := kl_nonneg' hξ hπl fun σ h => hsupp σ fun h' => (pinLaw_pos h').ne' h
  set z : V → ℝ := fun i => smean ξ i - smean π i with hz
  set v : V → ℝ := fun i => 1 - smean π i ^ 2 with hvdef
  set E := (1 + C * x) * (1 + 48 * C₁ * x) with hE
  have hE1 : 1 ≤ E := by
    have h1 : 0 ≤ C * x := by positivity
    have h2 : 0 ≤ 48 * C₁ * x := by positivity
    nlinarith [mul_nonneg h1 h2]
  have hz2 : ∀ i, |z i| ≤ 2 := fun i =>
    (abs_sub _ _).trans (by linarith [abs_smean_le_one hξ i, abs_smean_le_one hπl i])
  have hQ : ∑ i ∈ I, z i ^ 2 / (2 * v i) ≤ E / ρ * D :=
    quad_le hρ hE1 hv hz2 fun a ha0 ha =>
      dual_quad hρ hρ1 hα hC hC₁ hξ hsupp hv hmean hinf ha0 ha
  have hv1 : ∀ i ∈ I, 0 < v i ∧ v i ≤ 1 := fun i hi =>
    ⟨by linarith [show 1 / 8 ≤ v i from hv i hi], by
      simp only [hvdef]; linarith [sq_nonneg (smean π i)]⟩
  have hsq : ∑ i ∈ I, z i ^ 2 ≤ 2 * (E / ρ * D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2⟩ := hv1 i hi
    have e : 2 * (z i ^ 2 / (2 * v i)) = z i ^ 2 / v i := by field_simp
    rw [e, le_div_iff₀ h1]
    exact mul_le_of_le_one_right (sq_nonneg _) h2
  set E₁ := (1 + C) * (1 + 48 * C₁) with hE₁
  have hEE : E ≤ E₁ := by
    have h1 : C * x ≤ C := mul_le_of_le_one_right hC hx1
    have h2 : 48 * C₁ * x ≤ 48 * C₁ := mul_le_of_le_one_right (by positivity) hx1
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  set K := 2 * E₁ + 2 * C₁ with hK
  have hE0 : 0 < E := by linarith
  have hcube : ∑ i ∈ I, |z i| ^ 3 ≤ K * x / ρ * D := by
    have h1 := sum_cube_le_tail I hz2 hy0.le (htail y hy0)
    have e : C₁ * D / y ^ 2 = C₁ * y / ρ * D := by rw [← hy3]; field_simp
    calc ∑ i ∈ I, |z i| ^ 3 ≤ y * (2 * (E / ρ * D)) + 2 * (C₁ * y / ρ * D) := by
          rw [← e]
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsq hy0.le) le_rfl)
      _ = (2 * E + 2 * C₁) * y / ρ * D := by ring
      _ ≤ K * x / ρ * D := by rw [hK]; gcongr
  have hterm : ∀ i ∈ I, klB (smean ξ i) (smean π i) ≤
      z i ^ 2 / (2 * v i) + 4096 * |z i| ^ 3 := fun i hi => by
    refine klB_le_cubic (abs_smean_le_one hξ i) ?_ (hv i hi)
    rw [← sq_lt_one_iff_abs_lt_one]; linarith [hv i hi]
  have hEx : E ≤ 1 + (C + 48 * C₁ + 48 * C * C₁) * x := by
    have h1 : 0 ≤ 48 * C * C₁ * x := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hx1 h1]
  calc ∑ i ∈ I, klB (smean ξ i) (smean π i)
      ≤ ∑ i ∈ I, z i ^ 2 / (2 * v i) + 4096 * ∑ i ∈ I, |z i| ^ 3 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
    _ ≤ E / ρ * D + 4096 * (K * x / ρ * D) := by linarith
    _ = (E + 4096 * K * x) / ρ * D := by ring
    _ ≤ (1 + lowConst C C₁ * x) / ρ * D := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hρ.le) hD0
        unfold lowConst
        rw [← hE₁, ← hK]; linarith

end Low

end CriticalMixing.IsingUpper
