import CriticalMixing.HardCore.Upper.Rounds.Prefix
import CriticalMixing.HardCore.Upper.Rounds.Facts

/-!
# Charging an occupation deficit to entropy (Lemma 7.3)

Let `G_*` be the weighted sum of the deficits `U_Q` over the costly queries, and tilt the reference law
by `s G_*` at one value `s` with `1 / s` at most a power of `δ⁻¹`. By `NonlinearTilt` a further tilt by
`v W`, where `W` is one test, still changes the marginals by a small factor. Hence `W > δ` is unlikely
under the first tilt, and the partition function of `s G_*` is close to one. The variational formula
gives the bound. Convexity (`log_expZ_le`) replaces the two integrations of the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

open Shared (expZ expLaw mean_sub_log_le_kl expZ_pos expLaw_isLaw expLaw_expLaw)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem tilt_eq (p g : (V → Bool) → ℝ) : tilt p g = expLaw p g := rfl

/-- `log E_p e^f ≤ E_{p^f} f`. -/
theorem log_expZ_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) (f : Ω → ℝ) :
    Real.log (expZ p f) ≤ mean (expLaw p f) f := by
  have hZ := expZ_pos hp f
  have hL := expLaw_isLaw hp f
  have h0 := Shared.kl_nonneg_of_ac hL hp fun x hx => by rw [expLaw, hx, zero_mul, zero_div]
  have e : kl (expLaw p f) p = mean (expLaw p f) f - Real.log (expZ p f) := by
    have : ∀ x, expLaw p f x * Real.log (expLaw p f x / p x) =
        expLaw p f x * f x - expLaw p f x * Real.log (expZ p f) := by
      intro x
      by_cases hx : p x = 0
      · have : expLaw p f x = 0 := by rw [expLaw, hx, zero_mul, zero_div]
        simp [this]
      · rw [← mul_sub]
        congr 1
        rw [show expLaw p f x / p x = Real.exp (f x) / expZ p f by rw [expLaw]; field_simp,
          Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    simp only [kl, this, Finset.sum_sub_distrib, ← Finset.sum_mul, hL.sum_eq_one, one_mul, mean]
  linarith

/-- One test: the weighted deficit of the configuration `X`. -/
def dfc (p c : V → ℝ) (X : V → Bool) : ℝ := ∑ z, c z * (p z - if X z = true then 1 else 0)

theorem UQ_eq {M : ℕ} (t : ℝ) (p : V → ℝ) (ρ : Fin M → ℝ) (c : Fin M → V → ℝ) (X : V → Bool) :
    UQ t p ρ c X = ∑ k, ρ k * max (dfc p (c k) X - del t) 0 := rfl

theorem dfc_flip (p : V → ℝ) {c : V → ℝ} (hc : ∀ z, 0 ≤ c z) (X : V → Bool) (v : V) :
    |dfc p c X - dfc p c (Function.update X v false)| ≤ c v := by
  have e : dfc p c X - dfc p c (Function.update X v false) =
      -(c v * if X v = true then 1 else 0) := by
    unfold dfc
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
    · simp only [Function.update_self, Bool.false_eq_true, ite_false]; ring
    · intro z _ hz; simp [Function.update_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [e, abs_neg, abs_mul, abs_of_nonneg (hc v)]
  split_ifs <;> simp [hc v]

theorem UQ_nonneg {M : ℕ} (t : ℝ) (p : V → ℝ) {ρ : Fin M → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (c : Fin M → V → ℝ) (X : V → Bool) : 0 ≤ UQ t p ρ c X :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hρ k) (le_max_right _ _)

theorem UQ_flip {M : ℕ} (t : ℝ) (p : V → ℝ) {ρ : Fin M → ℝ} {c : Fin M → V → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (hc : ∀ k z, 0 ≤ c k z) (X : V → Bool) (v : V) :
    |UQ t p ρ c X - UQ t p ρ c (Function.update X v false)| ≤ ∑ k, ρ k * c k v := by
  rw [UQ_eq, UQ_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hρ k)]
  refine mul_le_mul_of_nonneg_left ?_ (hρ k)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact dfc_flip p (hc k) X v

theorem mean_dfc {q : (V → Bool) → ℝ} (hq : IsLaw q) (p c : V → ℝ) :
    mean q (dfc p c) = ∑ z, c z * (p z - occ q z) := by
  unfold dfc
  rw [Shared.mean_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Shared.mean_mul_left, Shared.mean_sub, Shared.mean_const hq]
  rfl

/-- The deficit `W` of one test is unlikely to exceed `δ` under a law `P` for which the further tilt by
`v W` has mean deficit at most `δ / 2`. -/
theorem excess_le {P : (V → Bool) → ℝ} (hP : IsLaw P) {W : (V → Bool) → ℝ} {v δ K : ℝ} (hv : 0 ≤ v)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hW : ∀ X, W X ≤ K)
    (hm : mean (expLaw P fun X => v * W X) W ≤ δ / 2) :
    mean P (fun X => max (W X - δ) 0) ≤ K * Real.exp (-(v * δ / 2)) := by
  have h1 : Real.log (expZ P fun X => v * W X) ≤ v * δ / 2 := by
    refine (log_expZ_le hP _).trans ?_
    rw [Shared.mean_mul_left]
    calc _ ≤ v * (δ / 2) := mul_le_mul_of_nonneg_left hm hv
      _ = _ := by ring
  have h2 : expZ P (fun X => v * W X) ≤ Real.exp (v * δ / 2) := by
    rw [← Real.exp_log (expZ_pos hP _)]; exact Real.exp_le_exp.2 h1
  have h3 : ∀ X, max (W X - δ) 0 ≤ K * Real.exp (-(v * δ)) * Real.exp (v * W X) := by
    intro X
    rw [mul_assoc, ← Real.exp_add]
    refine max_le ?_ (mul_nonneg hK (Real.exp_pos _).le)
    rcases le_total (W X) δ with h | h
    · exact (sub_nonpos.2 h).trans (mul_nonneg hK (Real.exp_pos _).le)
    · have h4 : 1 ≤ Real.exp (-(v * δ) + v * W X) := by
        rw [← Real.exp_zero]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left h hv
        linarith
      have h5 := le_mul_of_one_le_right hK h4
      linarith [hW X]
  refine (Shared.mean_mono hP h3).trans ?_
  rw [Shared.mean_mul_left]
  change K * Real.exp (-(v * δ)) * expZ P (fun X => v * W X) ≤ _
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The scale at which the exponential beats `δ² √t`. -/
theorem deficit_scale {K y : ℝ} (hK : 0 < K) (hy : 0 < y) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T →
      K * Real.exp (-(y ^ 3 * del t ^ 3 / (2 * √t) * del t / 2)) ≤ del t ^ 2 * √t / 4 := by
  obtain ⟨T, h1, h2, h3⟩ := rpow_mul_del_inv_pow_le 10 (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < y ^ 6 / (128 * K) by positivity)
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have h4 := h3 t h0 hT
  have hd := del_pos h0 (hT.trans h2)
  rw [← Real.sqrt_eq_rpow] at h4
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  set x := y ^ 3 * del t ^ 3 / (2 * √t) * del t / 2 with hx
  have hx0 : 0 < x := by positivity
  have h5 : Real.exp (-x) ≤ 2 / x ^ 2 := by
    have := Real.pow_div_factorial_le_exp x hx0.le 2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) this
    simp [Nat.factorial]
  refine (mul_le_mul_of_nonneg_left h5 hK.le).trans ?_
  have h6 : √t ≤ y ^ 6 / (128 * K) * del t ^ 10 := by
    rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h4
  have e : K * (2 / x ^ 2) = 32 * K / (y ^ 6 * del t ^ 8) * √t * √t := by
    rw [hx]; field_simp; norm_num
  rw [e]
  calc 32 * K / (y ^ 6 * del t ^ 8) * √t * √t ≤
        32 * K / (y ^ 6 * del t ^ 8) * (y ^ 6 / (128 * K) * del t ^ 10) * √t := by gcongr
    _ = _ := by field_simp; norm_num

end CriticalMixing.HardCoreUpper.Rounds
