import CriticalMixing.Core.Defs
import Mathlib.Algebra.BigOperators.Field

/-!
# One step of the heat-bath chain

`glauber w` acts on laws by averaging the updates `upd w v` and on functions by averaging the
conditional expectations `condExp w v`. All identities come from one change of variables,
`sum_update_swap`, which exchanges a configuration with its update at `v`.
-/

noncomputable section

namespace CriticalMixing

open Finset Matrix Function

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_update_swap (v : V) (G : (V → Bool) → (V → Bool) → ℝ) :
    ∑ σ, ∑ b, G σ (update σ v b) = ∑ σ, ∑ b, G (update σ v b) σ := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Function.Involutive.toPerm
    (fun p : (V → Bool) × Bool => (update p.1 v p.2, p.1 v)) ?_) _ _ ?_
  · rintro ⟨σ, b⟩; simp
  · rintro ⟨σ, b⟩
    change G σ (update σ v b) = G (update (update σ v b) v (σ v)) (update σ v b)
    simp

theorem sum_off (v : V) (σ : V → Bool) (F : (V → Bool) → ℝ) :
    ∑ τ, (if ∀ u, u ≠ v → τ u = σ u then F τ else 0) = ∑ b, F (update σ v b) := by
  rw [← Finset.sum_filter]
  have : (univ.filter fun τ : V → Bool => ∀ u, u ≠ v → τ u = σ u) =
      univ.image (fun b => update σ v b) := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨τ v, ?_⟩
      ext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu, h u hu]
    · rintro ⟨b, rfl⟩ u hu
      simp [hu]
  rw [this, Finset.sum_image]
  intro a _ b _ h
  exact update_injective σ v h

omit [Fintype V] in
theorem le_fiber {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (v : V) (σ : V → Bool) :
    w σ ≤ ∑ b, w (update σ v b) := by
  have := Finset.single_le_sum (f := fun b => w (update σ v b)) (fun b _ => hw _) (mem_univ (σ v))
  simpa using this

omit [Fintype V] in
theorem fiber_pos {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (v : V) {σ : V → Bool}
    (h : w σ ≠ 0) : 0 < ∑ b, w (update σ v b) :=
  lt_of_lt_of_le (lt_of_le_of_ne (hw σ) (Ne.symm h)) (le_fiber hw v σ)

/-- The chain acts on functions by averaging conditional expectations. -/
theorem glauber_mulVec (w : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    (glauber w *ᵥ f) σ = (∑ v, condExp w v f σ) / Fintype.card V := by
  simp only [mulVec, dotProduct, glauber]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [sum_off v σ (fun τ => (w τ / ∑ b, w (update σ v b)) * f τ), condExp, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The chain acts on laws by averaging the heat-bath updates. -/
theorem vecMul_glauber (w : (V → Bool) → ℝ) (ν : (V → Bool) → ℝ) (τ : V → Bool) :
    (ν ᵥ* glauber w) τ = (∑ v, upd w v ν τ) / Fintype.card V := by
  simp only [vecMul, dotProduct, glauber]
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ σ : V → Bool, (ν σ * if ∀ u, u ≠ v → τ u = σ u then
      w τ / ∑ b, w (update σ v b) else 0) =
      if ∀ u, u ≠ v → σ u = τ u then ν σ * (w τ / ∑ b, w (update σ v b)) else 0 := by
    intro σ
    rw [mul_ite, mul_zero]
    exact if_congr (forall₂_congr fun u _ => eq_comm) rfl rfl
  simp_rw [h]
  rw [sum_off v τ (fun σ => ν σ * (w τ / ∑ b, w (update σ v b))), upd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp

/-- A law supported on the support of the weight. -/
structure SuppLaw (w ν : (V → Bool) → ℝ) : Prop extends IsLaw ν where
  supp : ∀ σ, w σ = 0 → ν σ = 0

/-- A weight that defines a model: nonnegative with positive total. -/
structure IsWeight (w : (V → Bool) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ w σ
  pos : 0 < ∑ σ, w σ

theorem IsWeight.gibbs_law {w : (V → Bool) → ℝ} (hw : IsWeight w) : SuppLaw w (gibbs w) where
  nonneg σ := div_nonneg (hw.nonneg σ) hw.pos.le
  sum_eq_one := by
    simp only [gibbs]
    rw [← Finset.sum_div, div_self hw.pos.ne']
  supp σ h := by simp [gibbs, h]

theorem gibbs_eq_zero {w : (V → Bool) → ℝ} (hw : IsWeight w) {σ : V → Bool} :
    gibbs w σ = 0 ↔ w σ = 0 := by
  simp [gibbs, hw.pos.ne']

theorem gibbs_pos {w : (V → Bool) → ℝ} (hw : IsWeight w) {σ : V → Bool} (h : w σ ≠ 0) :
    0 < gibbs w σ :=
  div_pos (lt_of_le_of_ne (hw.nonneg σ) (Ne.symm h)) hw.pos

/-- An update keeps the law off `v`: it preserves means of functions that ignore `v`. -/
theorem sum_upd_mul {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : ∀ σ, w σ = 0 → ν σ = 0)
    (v : V) (h : (V → Bool) → ℝ) (hh : ∀ σ b, h (update σ v b) = h σ) :
    ∑ τ, upd w v ν τ * h τ = ∑ τ, ν τ * h τ := by
  have e1 : ∀ τ, upd w v ν τ * h τ =
      ∑ b, ν (update τ v b) * (w τ / ∑ b, w (update τ v b)) * h τ := by
    intro τ; rw [upd, Finset.sum_mul, Finset.sum_mul]
  simp_rw [e1]
  rw [sum_update_swap v (fun τ τ' => ν τ' * (w τ / ∑ b, w (update τ v b)) * h τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [update_idem, hh]
  by_cases h0 : w τ = 0
  · simp [hν τ h0]
  · have hp := fiber_pos hw.nonneg v h0
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div, div_self hp.ne', mul_one]

theorem SuppLaw.upd {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) (v : V) :
    SuppLaw w (upd w v ν) where
  nonneg τ := mul_nonneg (Finset.sum_nonneg fun b _ => hν.nonneg _)
    (div_nonneg (hw.nonneg τ) (Finset.sum_nonneg fun b _ => hw.nonneg _))
  sum_eq_one := by
    have := sum_upd_mul hw hν.supp v (fun _ => 1) (fun _ _ => rfl)
    simpa [hν.sum_eq_one] using this
  supp σ h := by simp [CriticalMixing.upd, h]

theorem SuppLaw.step [Nonempty V] {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) :
    SuppLaw w (ν ᵥ* glauber w) where
  nonneg τ := by
    rw [vecMul_glauber]
    exact div_nonneg (Finset.sum_nonneg fun v _ => (hν.upd hw v).nonneg τ) (Nat.cast_nonneg _)
  sum_eq_one := by
    simp_rw [vecMul_glauber]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [fun v => (hν.upd hw v).sum_eq_one]
    simp
  supp σ h := by
    rw [vecMul_glauber]
    simp [fun v => (hν.upd hw v).supp σ h]

theorem row_zero (w : (V → Bool) → ℝ) (σ : V → Bool) :
    (glauber w ^ 0) σ = Pi.single σ 1 := by
  ext τ
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem row_succ (w : (V → Bool) → ℝ) (k : ℕ) (σ : V → Bool) :
    (glauber w ^ (k + 1)) σ = (glauber w ^ k) σ ᵥ* glauber w := by
  rw [pow_succ]; rfl

theorem suppLaw_single {w : (V → Bool) → ℝ} {σ : V → Bool} (h : w σ ≠ 0) :
    SuppLaw w (Pi.single σ 1) where
  nonneg τ := by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  sum_eq_one := by simp
  supp τ hτ := by
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl; exact h hτ

/-- Started from a feasible configuration the chain stays a law on feasible configurations. -/
theorem suppLaw_row [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) {σ : V → Bool}
    (h : w σ ≠ 0) (k : ℕ) : SuppLaw w ((glauber w ^ k) σ) := by
  induction k with
  | zero => rw [row_zero]; exact suppLaw_single h
  | succ k ih => rw [row_succ]; exact ih.step hw

/-- To bound the mixing time from above it is enough to exhibit one good time. -/
theorem tmix_le {w : (V → Bool) → ℝ} (k : ℕ)
    (h : ∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4) : tmix w ≤ k :=
  iInf₂_le k h

theorem le_tmix {w : (V → Bool) → ℝ} {R : ℝ}
    (h : ∀ k : ℕ, (∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4) → R ≤ k) :
    ENNReal.ofReal R ≤ tmix w := by
  refine le_iInf₂ fun k hk => ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (h k hk)

end CriticalMixing
