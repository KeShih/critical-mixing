import CriticalMixing.HardCore.Upper.Density
import CriticalMixing.HardCore.Upper.Entropy.PinChain

/-!
# Averages over records

Linearity and monotonicity of `recE`, Jensen's inequality for the square root, and the passage from the
conditional laws to hard-core laws on the free set by `PosteriorBridge`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

section RecE

variable {ν : (V → Bool) → ℝ} {t r : ℝ}

theorem recE_mono (hν : ∀ X, 0 ≤ ν X) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 ≤ r) {f g : Rec V → ℝ}
    (h : ∀ X S E, ν X ≠ 0 → f (obs X S E) ≤ g (obs X S E)) : recE ν t r f ≤ recE ν t r g := by
  have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-r)
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : ν X = 0
  · rw [hX, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (hν X)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E _ => ?_) (bern_nonneg ht0 ht1 _ _)
  exact mul_le_mul_of_nonneg_left (h X S E hX) (bern_nonneg (by linarith) (by linarith) _ _)

theorem recE_add (f g : Rec V → ℝ) :
    recE ν t r (fun Y => f Y + g Y) = recE ν t r f + recE ν t r g := by
  simp only [recE, mul_add, Finset.sum_add_distrib]

theorem recE_mul (c : ℝ) (f : Rec V → ℝ) : recE ν t r (fun Y => c * f Y) = c * recE ν t r f := by
  simp only [recE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem recE_const (hν : IsLaw ν) (c : ℝ) : recE ν t r (fun _ => c) = c := by
  simp only [recE, ← Finset.sum_mul, sum_bern, hν.sum_eq_one, one_mul]

theorem recE_sum {ι : Type} (s : Finset ι) (f : ι → Rec V → ℝ) :
    recE ν t r (fun Y => ∑ i ∈ s, f i Y) = ∑ i ∈ s, recE ν t r (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [recE]
  | insert i s hi ih => simp only [Finset.sum_insert hi, recE_add, ih]

/-- Jensen's inequality for the square root. -/
theorem recE_sqrt_le (hν : IsLaw ν) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 ≤ r) {f : Rec V → ℝ}
    (hf : ∀ X S E, ν X ≠ 0 → 0 ≤ f (obs X S E)) :
    recE ν t r (fun Y => √(f Y)) ≤ √(recE ν t r f) := by
  have key : ∀ θ : ℝ, 0 < θ → recE ν t r (fun Y => √(f Y)) ≤ 1 / (2 * θ) * recE ν t r f + θ / 2 := by
    intro θ hθ
    have h := recE_mono (f := fun Y => √(f Y)) (g := fun Y => 1 / (2 * θ) * f Y + θ / 2)
      hν.nonneg ht0 ht1 hr fun X S E hX => by
        have h1 := Real.sq_sqrt (hf X S E hX)
        have e : 1 / (2 * θ) * f (obs X S E) + θ / 2 - √(f (obs X S E)) =
            (√(f (obs X S E)) - θ) ^ 2 / (2 * θ) := by
          rw [sub_sq, h1]; field_simp; ring
        have h2 : 0 ≤ (√(f (obs X S E)) - θ) ^ 2 / (2 * θ) := by positivity
        linarith
    rwa [recE_add, recE_mul, recE_const hν] at h
  have hm : 0 ≤ recE ν t r f := by
    have := recE_mono (f := fun _ => 0) (g := f) hν.nonneg ht0 ht1 hr hf
    rwa [recE_const hν] at this
  rcases hm.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key ε hε
    rw [← h0] at this
    linarith
  · have hs := Real.sqrt_pos.2 h0
    have h1 := key _ hs
    have h2 := Real.mul_self_sqrt h0.le
    have e : 1 / (2 * √(recE ν t r f)) * recE ν t r f = √(recE ν t r f) / 2 := by
      nth_rewrite 2 [← h2]; field_simp
    linarith

end RecE

/-! ## Conditional laws on the free set -/

theorem act_nonneg (G : SimpleGraph V) {lam : V → ℝ} (h : ∀ v, 0 ≤ lam v) (r : ℝ) (Y : Rec V)
    (v : V) : 0 ≤ act G lam r Y v := by
  unfold act; split_ifs <;> [exact le_rfl; exact mul_nonneg (h v) (Real.exp_pos _).le]

theorem act_le (G : SimpleGraph V) {lam : V → ℝ} (h : ∀ v, 0 ≤ lam v) (r : ℝ) (Y : Rec V)
    (v : V) : act G lam r Y v ≤ lam v * Real.exp (-r) := by
  unfold act; split_ifs <;> [exact mul_nonneg (h v) (Real.exp_pos _).le; exact le_rfl]

theorem act_sys {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} {b r : ℝ} (hS : Sys G d lam b)
    (Y : Rec V) : Sys G d (act G lam r Y) (b * Real.exp (-r)) where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg := act_nonneg G hS.nonneg r Y
  le v := (act_le G hS.nonneg r Y v).trans (by
    have := mul_le_mul_of_nonneg_right (hS.le v) (Real.exp_pos (-r)).le
    linarith [mul_right_comm b (lamC d) (Real.exp (-r))])

/-- The bridge for one record, in the form used below. -/
structure Bridge (G : SimpleGraph V) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) :
    Prop where
  sub : SubLaw (hcW G (act G lam r Y)) (freeLaw Y (post ν r Y))
  kl_eq : kl (freeLaw Y (post ν r Y)) (hc G (act G lam r Y)) =
    kl (post ν r Y) (post (hc G lam) r Y)
  marg_eq : ∑ i, berKL (occ (post ν r Y) i) (occ (post (hc G lam) r Y) i) =
    ∑ i, berKL (occ (freeLaw Y (post ν r Y)) i) (occ (hc G (act G lam r Y)) i)
  report_le : ∑ i, (occ (post ν r Y) i *
      Real.log (occ (post ν r Y) i / occ (post (hc G lam) r Y) i) -
        occ (post ν r Y) i + occ (post (hc G lam) r Y) i) ≤
    ∑ i, berKL (occ (freeLaw Y (post ν r Y)) i) (occ (hc G (act G lam r Y)) i)
  diss_le : diss (hcW G (act G lam r Y)) (freeLaw Y (post ν r Y)) ≤
    ∑ i, siteEnt (post (hc G lam) r Y) (post ν r Y) i
  kl_nonneg : 0 ≤ kl (post ν r Y) (post (hc G lam) r Y)

theorem bridge_of (h : PosteriorBridge) {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ}
    {ν : (V → Bool) → ℝ} {r : ℝ} (hS : Sys G d lam 1) (hν : SubLaw (hcW G lam) ν) (hr : 0 ≤ r)
    (X : V → Bool) (S E : Finset V) (hX : ν X ≠ 0) : Bridge G lam ν r (obs X S E) := by
  obtain ⟨_, h2, h3, h4, h5, _, h7⟩ := h V G d lam ν r hS hν hr X S E hX
  have hℓ := act_nonneg G hS.nonneg r (obs X S E)
  have hz : ∀ i, act G lam r (obs X S E) i = 0 →
      berKL (occ (freeLaw (obs X S E) (post ν r (obs X S E))) i)
        (occ (hc G (act G lam r (obs X S E))) i) = 0 := fun i hi => by
    rw [occ_eq_zero h2 hi, occ_eq_zero (hc_subLaw G hℓ) hi]; exact bernKL_self 0
  refine ⟨h2, h3, Finset.sum_congr rfl fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_, h7, ?_⟩
  · by_cases hi : act G lam r (obs X S E) i = 0
    · rw [hz i hi, h5 i hi]; exact bernKL_self _
    · rw [(h4 i hi).1, (h4 i hi).2]
  · by_cases hi : act G lam r (obs X S E) i = 0
    · rw [hz i hi, h5 i hi]
      by_cases h0 : occ (post (hc G lam) r (obs X S E)) i = 0
      · simp [h0]
      · simp [div_self h0]
    · rw [(h4 i hi).1, (h4 i hi).2]
      exact poisson_le_bernKL (Shared.marg_le_one h2.toIsLaw i) (ent_occ_lt_one G hℓ i).le
        fun h1 => absurd h1 (ent_occ_lt_one G hℓ i).ne
  · rw [← h3]
    exact Shared.kl_nonneg_of_ac h2.toIsLaw (hc_isLaw G hℓ) (h2.ac hℓ)

theorem siteEnt_gibbs {w : (V → Bool) → ℝ} (hw : ∑ σ, w σ ≠ 0) (ν : (V → Bool) → ℝ) (i : V) :
    siteEnt (gibbs w) ν i = siteEnt w ν i := by
  have e : upd (gibbs w) i ν = upd w i ν := by
    funext τ
    simp only [upd, gibbs, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hw]
  rw [siteEnt, siteEnt, e]

/-- A bound `D ≤ C A` for all conditional laws bounds the remaining entropy by the initial cost. -/
theorem Frem_le_of_diss (h₁ : PosteriorBridge) (h₂ : DataProcessing) {G : SimpleGraph V} {d : ℕ}
    {lam : V → ℝ} {ν : (V → Bool) → ℝ} {t r C : ℝ} (hS : Sys G d lam 1)
    (hν : SubLaw (hcW G lam) ν) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (h : ∀ (Y : Rec V) (ξ : (V → Bool) → ℝ), SubLaw (hcW G (act G lam r Y)) ξ →
      kl ξ (hc G (act G lam r Y)) ≤ C * diss (hcW G (act G lam r Y)) ξ) :
    Frem ν (hc G lam) t r ≤ C * diss (hcW G lam) ν := by
  have hμ := hc_isLaw G hS.nonneg
  have h3 : Frem ν (hc G lam) t r ≤ recE ν t r fun Y =>
      C * ∑ i, siteEnt (post (hc G lam) r Y) (post ν r Y) i := by
    refine recE_mono hν.nonneg ht0 ht1 hr fun X S E hX => ?_
    have hb := bridge_of h₁ hS hν hr X S E hX
    have h4 := h _ _ hb.sub
    rw [hb.kl_eq] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hb.diss_le hC)
  refine h3.trans ?_
  rw [recE_mul, recE_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC
  have hac : SubLaw (hc G lam) ν := ⟨hν.toIsLaw, hν.ac hS.nonneg⟩
  have h4 := h₂ V ν (hc G lam) hμ hac t r ht0 ht1 hr i
  rwa [hc, siteEnt_gibbs (sum_hcW_pos G hS.nonneg).ne'] at h4

end CriticalMixing.HardCoreUpper
