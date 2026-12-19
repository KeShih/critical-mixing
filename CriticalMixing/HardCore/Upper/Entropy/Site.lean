import CriticalMixing.Core.Chain
import CriticalMixing.HardCore.Upper.Basic
import CriticalMixing.HardCore.Upper.Interfaces
import CriticalMixing.Shared.CompareTilt

/-!
# One-site facts on hard-core laws with vertex-dependent activities
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Summing over the pairs of configurations that differ at `i` counts each configuration twice. -/
theorem sum_pair (i : V) (F : (V → Bool) → ℝ) :
    ∑ σ, (F (Function.update σ i true) + F (Function.update σ i false)) = 2 * ∑ σ, F σ := by
  have h := sum_update_swap i fun _ τ => F τ
  simp only [Fintype.sum_bool] at h
  rw [h, Finset.sum_add_distrib]; ring

/-- The neighbours of `i` are all vacant. -/
def Vac (G : SimpleGraph V) (σ : V → Bool) (i : V) : Prop := ∀ j, G.Adj i j → σ j = false

theorem indep_update_true (G : SimpleGraph V) (σ : V → Bool) (i : V) :
    Indep G (Function.update σ i true) ↔ Indep G (Function.update σ i false) ∧ Vac G σ i := by
  constructor
  · intro h
    refine ⟨fun u v huv hh => ?_, fun j hj => ?_⟩
    · have hu : u ≠ i := by rintro rfl; simp at hh
      have hv : v ≠ i := by rintro rfl; simp at hh
      exact h u v huv (by simpa [hu, hv] using hh)
    · have hji : j ≠ i := hj.ne'
      have := h i j hj
      simpa [hji] using this
  · rintro ⟨h, hv⟩ u v huv ⟨h1, h2⟩
    by_cases hu : u = i
    · subst hu
      have := hv v huv
      simp [huv.ne', this] at h2
    by_cases hv' : v = i
    · subst hv'
      have := hv u huv.symm
      simp [hu, this] at h1
    · exact h u v huv (by simpa [hu, hv'] using And.intro h1 h2)

/-- Occupying `i` multiplies the weight by its activity if the neighbours are vacant. -/
theorem ent_hcW_update_true (G : SimpleGraph V) (ℓ : V → ℝ) (σ : V → Bool) (i : V) :
    hcW G ℓ (Function.update σ i true) =
      (if Vac G σ i then ℓ i else 0) * hcW G ℓ (Function.update σ i false) := by
  have hprod : ∀ b : Bool, ∏ v, (if Function.update σ i b v = true then ℓ v else 1) =
      (if b = true then ℓ i else 1) * ∏ v ∈ univ.erase i, (if σ v = true then ℓ v else 1) := by
    intro b
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  unfold hcW
  by_cases h1 : Vac G σ i <;> by_cases h2 : Indep G (Function.update σ i false) <;>
    simp [indep_update_true, h1, h2, hprod]

theorem occ_mul_sum (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (i : V) :
    occ (hc G ℓ) i * ∑ σ, hcW G ℓ σ = ∑ σ, if σ i = true then hcW G ℓ σ else 0 := by
  have hZ := (sum_hcW_pos G hℓ).ne'
  rw [occ_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [hc, gibbs]; field_simp
  · ring

/-- A marginal is at most `ℓ / (1 + ℓ)`, in any hard-core law. -/
theorem occ_mul_le (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (i : V) :
    occ (hc G ℓ) i * (1 + ℓ i) ≤ ℓ i := by
  have hZ := sum_hcW_pos G hℓ
  have h1 := occ_mul_sum G hℓ i
  have h2 := sum_pair i fun σ => if σ i = true then hcW G ℓ σ else 0
  have h3 := sum_pair i fun σ => hcW G ℓ σ
  simp only [Function.update_self, ite_true, Bool.false_eq_true, ite_false, add_zero] at h2
  have h4 : (1 + ℓ i) * ∑ σ, hcW G ℓ (Function.update σ i true) ≤
      ℓ i * ∑ σ, (hcW G ℓ (Function.update σ i true) + hcW G ℓ (Function.update σ i false)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [ent_hcW_update_true]
    have h0 := hcW_nonneg G hℓ (Function.update σ i false)
    have := hℓ i
    split_ifs
    · nlinarith
    · nlinarith [mul_nonneg this h0]
  rw [h2, h3] at h4
  rw [← h1] at h4
  have : occ (hc G ℓ) i * (1 + ℓ i) * ∑ σ, hcW G ℓ σ ≤ ℓ i * ∑ σ, hcW G ℓ σ := by linarith
  exact le_of_mul_le_mul_right this hZ

theorem ent_occ_nonneg {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) : 0 ≤ occ p i :=
  Shared.marg_nonneg hp i

theorem occ_le (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (i : V) :
    occ (hc G ℓ) i ≤ ℓ i := by
  have h1 := occ_mul_le G hℓ i
  have h2 := mul_nonneg (ent_occ_nonneg (hc_isLaw G hℓ) i) (hℓ i)
  linarith

theorem ent_occ_lt_one (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (i : V) :
    occ (hc G ℓ) i < 1 := by
  have h1 := occ_mul_le G hℓ i
  have h2 := hℓ i
  by_contra h
  push Not at h
  nlinarith

/-- A site of zero activity is vacant under every law below the hard-core weight. -/
theorem occ_eq_zero {G : SimpleGraph V} {ℓ : V → ℝ} {ξ : (V → Bool) → ℝ} (h : SubLaw (hcW G ℓ) ξ)
    {i : V} (hi : ℓ i = 0) : occ ξ i = 0 := by
  rw [occ_eq_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hσ
  · refine h.supp σ ?_
    unfold hcW
    split_ifs
    · exact Finset.prod_eq_zero (mem_univ i) (by simp [hσ, hi])
    · rfl
  · rfl

theorem hc_subLaw (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    SubLaw (hcW G ℓ) (hc G ℓ) where
  toIsLaw := hc_isLaw G hℓ
  supp σ h := (hc_eq_zero G hℓ σ).2 h

theorem SubLaw.ac {G : SimpleGraph V} {ℓ : V → ℝ} {ξ : (V → Bool) → ℝ} (h : SubLaw (hcW G ℓ) ξ)
    (hℓ : ∀ v, 0 ≤ ℓ v) (σ : V → Bool) (hσ : hc G ℓ σ = 0) : ξ σ = 0 :=
  h.supp σ ((hc_eq_zero G hℓ σ).1 hσ)

/-- A marginal vanishes wherever the reference marginal does. -/
theorem occ_ac {π ξ : (V → Bool) → ℝ} (hπ : IsLaw π) (h : ∀ σ, π σ = 0 → ξ σ = 0) (i : V)
    (hi : occ π i = 0) : occ ξ i = 0 := by
  rw [occ_eq_sum] at hi ⊢
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun σ _ => by split_ifs <;> [exact hπ.nonneg σ; exact le_rfl])] at hi
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have := hi σ hσ
  split_ifs with h1
  · rw [ite_eq_left h1] at this; exact h σ this
  · rfl

theorem fld_nonneg {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (h : V → ℝ) (v : V) : 0 ≤ fld ℓ h v :=
  mul_nonneg (hℓ v) (Real.exp_pos _).le

theorem ent_lamC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < lamC d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold lamC; positivity

theorem Sys.weaken {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {b b' : ℝ} (h : Sys G d ℓ b)
    (hb : b ≤ b') : Sys G d ℓ b' where
  two_le := h.two_le
  degree_le := h.degree_le
  nonneg := h.nonneg
  le v := (h.le v).trans (mul_le_mul_of_nonneg_right hb (ent_lamC_pos h.two_le).le)

theorem NN_ge_one' (V : Type) [Fintype V] (d : ℕ) : 1 ≤ NN V d := by
  unfold NN; have : 0 ≤ (Fintype.card V : ℝ) / d := by positivity
  linarith

end CriticalMixing.HardCoreUpper
