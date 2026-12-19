import CriticalMixing.Ising.Upper.Setup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Basic facts on pinned Ising laws

Positivity and normalization of `pinLaw` and `pinned`, the identity
`pinned S μ τ = pinLaw _ G S τ 0` for the Gibbs law `μ`, and elementary facts on means and variances
of spins.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper

theorem spin_sq (b : Bool) : spin b ^ 2 = 1 := by cases b <;> simp [spin]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

theorem spin_le_one (b : Bool) : spin b ≤ 1 := by cases b <;> simp [spin]

theorem neg_one_le_spin (b : Bool) : -1 ≤ spin b := by cases b <;> simp [spin]

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

theorem gibbs_isLaw {Ω : Type} [Fintype Ω] {w : (Ω → Bool) → ℝ} [DecidableEq Ω]
    (h0 : ∀ σ, 0 ≤ w σ) (h : 0 < ∑ σ, w σ) : IsLaw (gibbs w) where
  nonneg σ := div_nonneg (h0 σ) h.le
  sum_eq_one := by simp only [gibbs]; rw [← Finset.sum_div, div_self h.ne']

variable {V : Type} [Fintype V] [DecidableEq V]

section Agree

variable {S : Finset V} {σ τ τ' : V → Bool}

theorem Agree.refl (S : Finset V) (σ : V → Bool) : Agree S σ σ := fun _ _ => rfl

theorem Agree.symm (h : Agree S σ τ) : Agree S τ σ := fun v hv => (h v hv).symm

theorem Agree.trans (h : Agree S σ τ) (h' : Agree S τ τ') : Agree S σ τ' :=
  fun v hv => (h v hv).trans (h' v hv)

theorem agree_comm : Agree S σ τ ↔ Agree S τ σ := ⟨Agree.symm, Agree.symm⟩

theorem Agree.congr_right (h : Agree S τ τ') : Agree S σ τ ↔ Agree S σ τ' :=
  ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

@[simp] theorem agree_empty : Agree ∅ σ τ := fun _ h => absurd h (Finset.notMem_empty _)

theorem agree_univ : Agree univ σ τ ↔ σ = τ :=
  ⟨fun h => funext fun v => h v (mem_univ v), fun h => h ▸ Agree.refl _ _⟩

theorem agree_insert {i : V} : Agree (insert i S) σ τ ↔ σ i = τ i ∧ Agree S σ τ := by
  simp [Agree]

end Agree

section PinLaw

variable {J : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ σ : V → Bool} {a : V → ℝ}

theorem pinWeight_nonneg (σ : V → Bool) : 0 ≤ pinWeight J G S τ a σ := by
  unfold pinWeight; split_ifs <;> positivity

theorem pinWeight_pos (h : Agree S σ τ) : 0 < pinWeight J G S τ a σ := by
  unfold pinWeight; rw [ite_eq_left h]; positivity

theorem sum_pinWeight_pos : 0 < ∑ σ, pinWeight J G S τ a σ :=
  Finset.sum_pos' (fun σ _ => pinWeight_nonneg σ) ⟨τ, mem_univ _, pinWeight_pos (Agree.refl S τ)⟩

theorem pinLaw_isLaw : IsLaw (pinLaw J G S τ a) :=
  gibbs_isLaw pinWeight_nonneg sum_pinWeight_pos

theorem pinLaw_pos (h : Agree S σ τ) : 0 < pinLaw J G S τ a σ :=
  div_pos (pinWeight_pos h) sum_pinWeight_pos

theorem pinLaw_eq_zero (h : ¬ Agree S σ τ) : pinLaw J G S τ a σ = 0 := by
  simp [pinLaw, gibbs, pinWeight, h]

theorem critLaw_isLaw [Interaction] {Δ : ℕ} : IsLaw (critLaw Δ G S τ a) := pinLaw_isLaw

theorem isingWeight_eq (β : ℝ) (G : SimpleGraph V) (σ : V → Bool) :
    isingWeight β G σ = Real.exp (energy (fun _ => β) G σ) := by
  simp only [isingWeight, energy, bond, Finset.mul_sum]

theorem isingWeight_pos (β : ℝ) (G : SimpleGraph V) (σ : V → Bool) : 0 < isingWeight β G σ := by
  rw [isingWeight_eq]; positivity

theorem gibbs_ising_isLaw (β : ℝ) (G : SimpleGraph V) : IsLaw (gibbs (isingWeight β G)) :=
  gibbs_isLaw (fun σ => (isingWeight_pos β G σ).le)
    (Finset.sum_pos (fun σ _ => isingWeight_pos β G σ) univ_nonempty)

theorem gibbs_ising_pos (β : ℝ) (G : SimpleGraph V) (σ : V → Bool) :
    0 < gibbs (isingWeight β G) σ :=
  div_pos (isingWeight_pos β G σ) (Finset.sum_pos (fun σ _ => isingWeight_pos β G σ) univ_nonempty)

end PinLaw

section Pinned

variable {S : Finset V} {p : (V → Bool) → ℝ} {τ σ : V → Bool}

theorem margin_congr (h : Agree S σ τ) : margin S p σ = margin S p τ := by
  unfold margin
  exact Finset.sum_congr rfl fun _ _ => by simp only [h.congr_right]

theorem le_margin (hp : ∀ σ, 0 ≤ p σ) (τ : V → Bool) : p τ ≤ margin S p τ := by
  unfold margin
  refine le_trans (by simp [Agree.refl])
    (Finset.single_le_sum (f := fun σ => if Agree S σ τ then p σ else 0)
      (fun σ _ => ?_) (mem_univ τ))
  split_ifs; exacts [hp σ, le_rfl]

theorem margin_pos (hp : ∀ σ, 0 ≤ p σ) (h : 0 < p τ) : 0 < margin S p τ :=
  h.trans_le (le_margin hp τ)

theorem pinned_eq_zero (h : ¬ Agree S σ τ) : pinned S p τ σ = 0 := ite_eq_right h

theorem pinned_congr {τ' : V → Bool} (h : Agree S τ τ') : pinned S p τ = pinned S p τ' := by
  funext σ; unfold pinned; simp only [h.congr_right, margin_congr h]

theorem pinned_isLaw (hp : ∀ σ, 0 ≤ p σ) (h : 0 < margin S p τ) : IsLaw (pinned S p τ) where
  nonneg σ := by unfold pinned; split_ifs; exacts [div_nonneg (hp σ) h.le, le_rfl]
  sum_eq_one := by
    have : ∀ σ, pinned S p τ σ = (if Agree S σ τ then p σ else 0) / margin S p τ := fun σ => by
      unfold pinned; split_ifs <;> simp
    simp_rw [this]
    rw [← Finset.sum_div]; exact div_self h.ne'

/-- The pinned Gibbs law is the Ising law with pins and no field. -/
theorem pinned_gibbs (β : ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) :
    pinned S (gibbs (isingWeight β G)) τ = pinLaw (fun _ => β) G S τ 0 := by
  have hZ : 0 < ∑ σ, isingWeight β G σ :=
    Finset.sum_pos (fun σ _ => isingWeight_pos β G σ) univ_nonempty
  have e : ∀ σ, pinWeight (fun _ => β) G S τ 0 σ =
      if Agree S σ τ then isingWeight β G σ else 0 := fun σ => by
    simp [pinWeight, isingWeight_eq]
  have hm : margin S (gibbs (isingWeight β G)) τ =
      (∑ σ, pinWeight (fun _ => β) G S τ 0 σ) / ∑ σ, isingWeight β G σ := by
    unfold margin; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [e]; split_ifs <;> simp [gibbs]
  funext σ
  have hW : 0 < ∑ σ, pinWeight (fun _ => β) G S τ 0 σ := sum_pinWeight_pos
  unfold pinned pinLaw
  rw [hm]
  unfold gibbs
  rw [e σ]
  split_ifs
  · field_simp
  · simp

end Pinned

section Moments

variable {p : (V → Bool) → ℝ} {S : Finset V} {τ : V → Bool}

/-- The expectation of a function of one spin. -/
theorem sum_mul_spin_fun (hp : IsLaw p) (i : V) (g : Bool → ℝ) :
    ∑ σ, p σ * g (σ i) =
      (1 + smean p i) / 2 * g true + (1 - smean p i) / 2 * g false := by
  have h : ∀ σ, p σ * g (σ i) = p σ * ((g true + g false) / 2) +
      p σ * spin (σ i) * ((g true - g false) / 2) := fun σ => by
    cases h : σ i <;> simp [spin] <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp.sum_eq_one]
  simp only [smean]; ring

theorem abs_smean_le_one (hp : IsLaw p) (i : V) : |smean p i| ≤ 1 := by
  unfold smean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul, abs_spin, mul_one]
  rw [Finset.sum_congr rfl fun σ _ => abs_of_nonneg (hp.nonneg σ), hp.sum_eq_one]

/-- At a pinned site the mean is the pinned value. -/
theorem smean_of_mem (hp : IsLaw p) (h0 : ∀ σ, ¬ Agree S σ τ → p σ = 0) {i : V} (hi : i ∈ S) :
    smean p i = spin (τ i) := by
  unfold smean
  rw [← one_mul (spin (τ i)), ← hp.sum_eq_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : Agree S σ τ
  · rw [h i hi]
  · simp [h0 σ h]

theorem svar_eq (hp : IsLaw p) (i : V) : svar p i = 1 - smean p i ^ 2 := by
  unfold svar scov
  simp_rw [spin_mul_self, mul_one]
  rw [hp.sum_eq_one, sq]

theorem svar_le_one (hp : IsLaw p) (i : V) : svar p i ≤ 1 := by
  rw [svar_eq hp]; nlinarith [sq_nonneg (smean p i)]

end Moments

end CriticalMixing.IsingUpper
