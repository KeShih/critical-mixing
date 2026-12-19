import CriticalMixing.Core.Chain
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entropy along the chain

`tv_sq_le_kl` is Pinsker's inequality with a worse constant, proved through the Hellinger distance.
`kl_upd` is the chain rule for one update, and `kl_step` says that one step of the chain removes at
least `diss w ν / n` from the relative entropy.
-/

noncomputable section

namespace CriticalMixing

open Finset Matrix Function

section Law

variable {Ω : Type*} [Fintype Ω]

theorem kl_term_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → p = 0) :
    p - q + (√p - √q) ^ 2 ≤ p * Real.log (p / q) := by
  have e : p - q + (√p - √q) ^ 2 = 2 * p - 2 * (√p * √q) := by
    have h1 := Real.sq_sqrt hp
    have h2 := Real.sq_sqrt hq
    ring_nf; rw [h1, h2]; ring
  rw [e]
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  have hq' : 0 < q := lt_of_le_of_ne hq fun h0 => hp'.ne' (h h0.symm)
  have ha := Real.sqrt_pos.2 hp'
  have hb := Real.sqrt_pos.2 hq'
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  have h2 : Real.log (p / q) = 2 * Real.log (√p / √q) := by
    rw [← Real.sqrt_div' _ hq, Real.log_sqrt (div_pos hp' hq').le]; ring
  rw [h2]
  have h3 : p * (1 - (√p / √q)⁻¹) = p - √p * √q := by
    have := Real.mul_self_sqrt hp
    rw [inv_div, mul_sub, mul_one]
    congr 1
    rw [mul_div_assoc', div_eq_iff ha.ne']
    nth_rewrite 1 [← this]; ring
  have h4 := mul_le_mul_of_nonneg_left hl hp
  rw [h3] at h4
  linarith

/-- Pinsker's inequality, with constant `1` in place of `1/2`. -/
theorem tv_sq_le_kl {p q : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ x, q x = 0 → p x = 0) :
    tv p q ^ 2 ≤ kl p q := by
  have h1 : ∑ x, (√(p x) - √(q x)) ^ 2 ≤ kl p q := by
    have := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
      kl_term_lower (hp.nonneg x) (hq.nonneg x) (h x)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one] at this
    simpa [kl] using this
  have h2 : ∑ x, (√(p x) + √(q x)) ^ 2 ≤ 4 := by
    have : ∀ x ∈ univ, (√(p x) + √(q x)) ^ 2 ≤ 2 * p x + 2 * q x := by
      intro x _
      have e1 := Real.sq_sqrt (hp.nonneg x)
      have e2 := Real.sq_sqrt (hq.nonneg x)
      nlinarith [sq_nonneg (√(p x) - √(q x))]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one]
    norm_num
  have h3 : (∑ x, |p x - q x|) ^ 2 ≤
      (∑ x, (√(p x) - √(q x)) ^ 2) * ∑ x, (√(p x) + √(q x)) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
      (fun _ _ => sq_nonneg _) fun x _ => le_of_eq ?_
    rw [sq_abs, ← mul_pow]
    congr 1
    have e1 := Real.mul_self_sqrt (hp.nonneg x)
    have e2 := Real.mul_self_sqrt (hq.nonneg x)
    linear_combination -e1 + e2
  have h0 : 0 ≤ ∑ x, (√(p x) - √(q x)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 h0)
  rw [tv, div_pow]
  linarith

theorem kl_nonneg {p q : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ x, q x = 0 → p x = 0) :
    0 ≤ kl p q := (sq_nonneg _).trans (tv_sq_le_kl hp hq h)

/-- Relative entropy is convex in its first argument. -/
theorem kl_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] (ν : ι → Ω → ℝ) {q : Ω → ℝ}
    (hν : ∀ i x, 0 ≤ ν i x) (hq : ∀ x, 0 ≤ q x) :
    kl (fun x => (∑ i, ν i x) / Fintype.card ι) q ≤ (∑ i, kl (ν i) q) / Fintype.card ι := by
  simp only [kl]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rcases (hq x).eq_or_lt with h0 | h0
  · simp [← h0]
  have hj := Real.convexOn_mul_log.map_sum_le (t := univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i => ν i x / q x) (fun _ _ => inv_nonneg.2 hc.le)
    (by simp [hc.ne']) (fun i _ => Set.mem_Ici.2 (div_nonneg (hν i x) h0.le))
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hj
  have hj' := mul_le_mul_of_nonneg_left hj h0.le
  have e1 : (Fintype.card ι : ℝ)⁻¹ * ((∑ i, ν i x) / q x) =
      (∑ i, ν i x) / Fintype.card ι / q x := by field_simp
  rw [e1] at hj'
  have e2 : q x * ((∑ i, ν i x) / Fintype.card ι / q x *
      Real.log ((∑ i, ν i x) / Fintype.card ι / q x)) =
      (∑ i, ν i x) / Fintype.card ι * Real.log ((∑ i, ν i x) / Fintype.card ι / q x) := by
    rw [← mul_assoc, mul_div_cancel₀ _ h0.ne']
  have e3 : q x * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ν i x / q x * Real.log (ν i x / q x)) =
      (∑ i, ν i x * Real.log (ν i x / q x)) / Fintype.card ι := by
    rw [mul_left_comm, Finset.mul_sum, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ h0.ne']
  rw [e2, e3] at hj'
  exact hj'

end Law

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The chain rule: an update at `v` removes exactly `siteEnt w ν v` from the relative entropy. -/
theorem kl_upd {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) (v : V) :
    kl (upd w v ν) (gibbs w) = kl ν (gibbs w) - siteEnt w ν v := by
  set Z := ∑ σ, w σ with hZ
  have hZ0 : 0 < Z := hw.pos
  let h : (V → Bool) → ℝ := fun τ =>
    Real.log ((∑ b, ν (update τ v b)) * Z / ∑ b, w (update τ v b))
  have hh : ∀ σ b, h (update σ v b) = h σ := fun σ b => by simp only [h, update_idem]
  have key := sum_upd_mul hw hν.supp v h hh
  have e1 : kl (upd w v ν) (gibbs w) = ∑ τ, upd w v ν τ * h τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h0 : w τ = 0
    · simp [(hν.upd hw v).supp τ h0]
    · congr 2
      have hp := fiber_pos hw.nonneg v h0
      simp only [upd, gibbs, ← hZ]
      field_simp
  rw [e1, key, kl, siteEnt, kl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h0 : ν τ = 0
  · simp [h0]
  have hw0 : w τ ≠ 0 := fun h1 => h0 (hν.supp τ h1)
  have hp := fiber_pos hw.nonneg v hw0
  have hf := fiber_pos hν.nonneg v h0
  have hw0' : 0 < w τ := lt_of_le_of_ne (hw.nonneg τ) (Ne.symm hw0)
  have hn : 0 < ν τ := lt_of_le_of_ne (hν.nonneg τ) (Ne.symm h0)
  rw [← mul_sub]
  congr 1
  rw [← Real.log_div (by simp only [gibbs, ← hZ]; positivity) (by simp only [upd]; positivity)]
  simp only [h, upd, gibbs, ← hZ]
  congr 1
  field_simp

/-- One step of the chain removes at least `diss w ν / n` from the relative entropy. -/
theorem kl_step [Nonempty V] {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) :
    kl (ν ᵥ* glauber w) (gibbs w) ≤ kl ν (gibbs w) - diss w ν / Fintype.card V := by
  have e : ν ᵥ* glauber w = fun τ => (∑ v, upd w v ν τ) / Fintype.card V :=
    funext fun τ => vecMul_glauber w ν τ
  rw [e]
  refine (kl_avg_le (fun v => upd w v ν) (fun v => (hν.upd hw v).nonneg)
    hw.gibbs_law.nonneg).trans (le_of_eq ?_)
  simp_rw [kl_upd hw hν]
  rw [Finset.sum_sub_distrib, diss, sub_div]
  simp

theorem kl_gibbs_nonneg {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) :
    0 ≤ kl ν (gibbs w) :=
  kl_nonneg hν.toIsLaw hw.gibbs_law.toIsLaw fun σ h => hν.supp σ ((gibbs_eq_zero hw).1 h)

theorem tv_gibbs_le {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν)
    (h : kl ν (gibbs w) ≤ 1 / 16) : tv ν (gibbs w) ≤ 1 / 4 := by
  have h1 := tv_sq_le_kl hν.toIsLaw hw.gibbs_law.toIsLaw
    fun σ h => hν.supp σ ((gibbs_eq_zero hw).1 h)
  refine le_of_sq_le_sq ?_ (by norm_num)
  linarith

/-- The relative entropy of a point mass is the logarithm of the inverse probability. -/
theorem kl_single {w : (V → Bool) → ℝ} (σ : V → Bool) :
    kl (Pi.single σ 1) (gibbs w) = Real.log ((∑ τ, w τ) / w σ) := by
  rw [kl, Finset.sum_eq_single σ]
  · simp [gibbs]
  · intro τ _ h; simp [h]
  · simp

end CriticalMixing
