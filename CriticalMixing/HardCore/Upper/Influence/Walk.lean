import CriticalMixing.HardCore.Upper.Basic
import CriticalMixing.HardCore.Upper.Interfaces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Derivative masses and the uniform walk: one step, linearity, and `WalkContraction`

* marginals of queries: `pr_nonneg`, `pr_le_one`, `pr_dead`, `pr_le_lam`;
* `Zg` and `uw` as positive linear operators, `Zg_add`: splitting a path of length `j + k`;
* `step_square`: `K` has square row sum at most `1 / d`;
* `walkContraction`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → ℝ} {d : ℕ}
  {Ω : V → Ord V → ℝ}

/-! ## Marginals of queries -/

theorem cut_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (A : Finset V) (v : V) : 0 ≤ cut ℓ A v := by
  unfold cut; split_ifs <;> [exact le_rfl; exact hℓ v]

theorem occ_nonneg' {p : (V → Bool) → ℝ} (hp : IsLaw p) (v : V) : 0 ≤ occ p v := by
  rw [occ_eq_sum]
  exact Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hp.nonneg σ; exact le_rfl]

theorem occ_le_one' {p : (V → Bool) → ℝ} (hp : IsLaw p) (v : V) : occ p v ≤ 1 := by
  rw [occ_eq_sum, ← hp.sum_eq_one]
  exact Finset.sum_le_sum fun σ _ => by split_ifs <;> [exact le_rfl; exact hp.nonneg σ]

theorem pr_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : 0 ≤ pr G ℓ Q :=
  occ_nonneg' (hc_isLaw G (cut_nonneg hℓ Q.1)) _

theorem pr_le_one (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : pr G ℓ Q ≤ 1 :=
  occ_le_one' (hc_isLaw G (cut_nonneg hℓ Q.1)) _

/-- A site of zero activity is vacant. -/
theorem occ_hc_zero (ℓ : V → ℝ) {v : V} (hv : ℓ v = 0) : occ (hc G ℓ) v = 0 := by
  rw [occ_eq_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with h
  · have : hcW G ℓ σ = 0 := by
      unfold hcW
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [ite_eq_left h, hv])
      · rfl
    rw [hc, gibbs, this, zero_div]
  · rfl

theorem pr_dead {Q : St V} (h : ¬Live ℓ Q) : pr G ℓ Q = 0 := by
  refine occ_hc_zero _ ?_
  unfold cut
  split_ifs with h1
  · rfl
  · by_contra h2; exact h ⟨h1, h2⟩

/-- The slots of a query that are not deleted. -/
def slots (G : SimpleGraph V) (Q : St V) : Finset V := (G.neighborFinset Q.2).filter fun u => u ∉ Q.1

theorem card_slots_le (hG : ∀ v, G.degree v ≤ d + 1) (Q : St V) : (slots G Q).card ≤ d + 1 :=
  (Finset.card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree _).le.trans (hG _))

theorem card_slots_nontop (hG : ∀ v, G.degree v ≤ d + 1) {Q : St V} (hQ : Nontop G Q) :
    (slots G Q).card ≤ d := by
  obtain ⟨u, hu, hadj⟩ := hQ
  have h1 : slots G Q ⊆ (G.neighborFinset Q.2).erase u := by
    intro w hw
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_erase.2 ⟨?_, h2⟩
    rintro rfl
    exact h3 hu
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (by simpa using hadj), G.card_neighborFinset_eq_degree] at h2
  have := hG Q.2
  omega

theorem child_dead {ρ : Ord V} {Q : St V} {u : V} (hu : u ∈ Q.1) : ¬Live ℓ (child G ρ Q u) :=
  fun h => h.1 (Finset.mem_union_left _ hu)

theorem child_nontop {ρ : Ord V} {Q : St V} {u : V} (hu : u ∈ G.neighborFinset Q.2) :
    Nontop G (child G ρ Q u) :=
  ⟨Q.2, Finset.mem_union_right _ (Finset.mem_insert_self _ _), by
    simpa [child] using ((G.mem_neighborFinset _ _).1 hu).symm⟩

/-- A sum over the neighbours whose terms vanish at dead children is a sum over the slots. -/
theorem sum_slots (Q : St V) (F : V → ℝ) (hF : ∀ u ∈ Q.1, F u = 0) :
    ∑ u ∈ G.neighborFinset Q.2, F u = ∑ u ∈ slots G Q, F u := by
  rw [slots, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ Q.1
  · rw [ite_eq_right (not_not.2 h), hF u h]
  · rw [ite_eq_left h]

/-! ## The order average -/

theorem ord_sum_mono (hΩ : IsOrd Ω) (v : V) {f g : Ord V → ℝ} (h : ∀ ρ, f ρ ≤ g ρ) :
    ∑ ρ, Ω v ρ * f ρ ≤ ∑ ρ, Ω v ρ * g ρ :=
  Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) ((hΩ v).nonneg ρ)

theorem ord_sum_le (hΩ : IsOrd Ω) (v : V) {f : Ord V → ℝ} {M : ℝ} (h : ∀ ρ, f ρ ≤ M) :
    ∑ ρ, Ω v ρ * f ρ ≤ M := by
  refine (ord_sum_mono hΩ v h).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, (hΩ v).sum_eq_one, one_mul]

theorem ord_sum_nonneg (hΩ : IsOrd Ω) (v : V) {f : Ord V → ℝ} (h : ∀ ρ, 0 ≤ f ρ) :
    0 ≤ ∑ ρ, Ω v ρ * f ρ :=
  Finset.sum_nonneg fun ρ _ => mul_nonneg ((hΩ v).nonneg ρ) (h ρ)

theorem ord_sum_const (hΩ : IsOrd Ω) (v : V) (M : ℝ) : ∑ ρ, Ω v ρ * M = M := by
  rw [← Finset.sum_mul, (hΩ v).sum_eq_one, one_mul]

/-- Jensen's inequality for the order average. -/
theorem ord_sum_sq_le (hΩ : IsOrd Ω) (v : V) (f : Ord V → ℝ) :
    (∑ ρ, Ω v ρ * f ρ) ^ 2 ≤ ∑ ρ, Ω v ρ * f ρ ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun ρ => Ω v ρ * f ρ) (f := fun ρ => Ω v ρ) (g := fun ρ => Ω v ρ * f ρ ^ 2)
    (fun ρ _ => (hΩ v).nonneg ρ) (fun ρ _ => mul_nonneg ((hΩ v).nonneg ρ) (sq_nonneg _))
    (fun ρ _ => le_of_eq (by ring))
  rwa [(hΩ v).sum_eq_one, one_mul] at h

/-! ## The operators `Zg` and `uw` -/

theorem Kc_nonneg (Q Q' : St V) : 0 ≤ Kc G ℓ Q Q' := Real.sqrt_nonneg _

theorem Kc_dead {Q Q' : St V} (h : ¬Live ℓ Q') : Kc G ℓ Q Q' = 0 := by
  rw [Kc, pr_dead h, mul_zero, Real.sqrt_zero]

theorem Kc_dead_left {Q Q' : St V} (h : ¬Live ℓ Q) : Kc G ℓ Q Q' = 0 := by
  rw [Kc, pr_dead h, zero_mul, Real.sqrt_zero]

theorem Zg_dead {g : St V → ℝ} {Q : St V} (h : ¬Live ℓ Q) : ∀ j, Zg G Ω ℓ g j Q = 0
  | 0 => by rw [Zg, ite_eq_right h]
  | j + 1 => by simp [Zg, Kc_dead_left h]

theorem Zg_nonneg (hΩ : IsOrd Ω) {g : St V → ℝ} (hg : ∀ Q, 0 ≤ g Q) :
    ∀ j Q, 0 ≤ Zg G Ω ℓ g j Q
  | 0, Q => by rw [Zg]; split_ifs <;> [exact hg Q; exact le_rfl]
  | j + 1, Q => ord_sum_nonneg hΩ _ fun ρ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (Kc_nonneg _ _) (Zg_nonneg hΩ hg j _)

/-- Monotonicity in the terminal weight, for comparisons that hold at live nontop queries. -/
theorem Zg_mono (hΩ : IsOrd Ω) {f g : St V → ℝ} (h : ∀ Q, Nontop G Q → Live ℓ Q → f Q ≤ g Q) :
    ∀ j Q, Nontop G Q → Zg G Ω ℓ f j Q ≤ Zg G Ω ℓ g j Q
  | 0, Q, hQ => by
    rw [Zg, Zg]; split_ifs with hl <;> [exact h Q hQ hl; exact le_rfl]
  | j + 1, Q, _ => ord_sum_mono hΩ _ fun ρ => Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (Zg_mono hΩ h j _ (child_nontop hu)) (Kc_nonneg _ _)

theorem Zg_lin (f g : St V → ℝ) (x y : ℝ) : ∀ j Q,
    Zg G Ω ℓ (fun Q => x * f Q + y * g Q) j Q = x * Zg G Ω ℓ f j Q + y * Zg G Ω ℓ g j Q
  | 0, Q => by simp only [Zg]; split_ifs <;> ring
  | j + 1, Q => by
    simp only [Zg, Zg_lin f g x y j, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => by ring

theorem Zg_smul (f : St V → ℝ) (x : ℝ) (j : ℕ) (Q : St V) :
    Zg G Ω ℓ (fun Q => x * f Q) j Q = x * Zg G Ω ℓ f j Q := by
  simpa using Zg_lin (G := G) (Ω := Ω) (ℓ := ℓ) f f x 0 j Q

/-- The terminal weight only matters at live queries. -/
theorem Zg_congr {f g : St V → ℝ} (h : ∀ Q, Live ℓ Q → f Q = g Q) :
    ∀ j Q, Zg G Ω ℓ f j Q = Zg G Ω ℓ g j Q
  | 0, Q => by rw [Zg, Zg]; split_ifs with hl <;> [exact h Q hl; rfl]
  | j + 1, Q => by simp only [Zg, Zg_congr h j]

/-- Cutting a path of length `j + k` after `j` steps. -/
theorem Zg_add (g : St V → ℝ) (k : ℕ) : ∀ j Q,
    Zg G Ω ℓ g (j + k) Q = Zg G Ω ℓ (Zg G Ω ℓ g k) j Q
  | 0, Q => by
    rw [Nat.zero_add, Zg]
    split_ifs with h
    · rfl
    · exact Zg_dead h k
  | j + 1, Q => by
    rw [Nat.add_right_comm, Zg, Zg]
    simp only [Zg_add g k j]

theorem uw_mono (hΩ : IsOrd Ω) {f g : St V → ℝ} (h : ∀ Q, f Q ≤ g Q) (Q : St V) :
    uw G d Ω ℓ f Q ≤ uw G d Ω ℓ g Q := by
  refine ord_sum_mono hΩ _ fun ρ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  exact Finset.sum_le_sum fun u _ => by split_ifs <;> [exact h _; exact le_rfl]

theorem uw_nonneg (hΩ : IsOrd Ω) {f : St V → ℝ} (h : ∀ Q, 0 ≤ f Q) (Q : St V) :
    0 ≤ uw G d Ω ℓ f Q :=
  ord_sum_nonneg hΩ _ fun ρ => div_nonneg
    (Finset.sum_nonneg fun u _ => by split_ifs <;> [exact h _; exact le_rfl]) (Nat.cast_nonneg d)

theorem uw_iter_nonneg (hΩ : IsOrd Ω) {f : St V → ℝ} (h : ∀ Q, 0 ≤ f Q) :
    ∀ j Q, 0 ≤ (uw G d Ω ℓ)^[j] f Q
  | 0, Q => h Q
  | j + 1, Q => by
    rw [Function.iterate_succ_apply']
    exact uw_nonneg hΩ (uw_iter_nonneg hΩ h j) Q

theorem uw_iter_mono (hΩ : IsOrd Ω) {f g : St V → ℝ} (h : ∀ Q, f Q ≤ g Q) :
    ∀ j Q, (uw G d Ω ℓ)^[j] f Q ≤ (uw G d Ω ℓ)^[j] g Q
  | 0, Q => h Q
  | j + 1, Q => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact uw_mono hΩ (uw_iter_mono hΩ h j) Q

theorem uw_smul (x : ℝ) (f : St V → ℝ) (Q : St V) :
    uw G d Ω ℓ (fun Q => x * f Q) Q = x * uw G d Ω ℓ f Q := by
  simp only [uw, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem uw_iter_smul (x : ℝ) (f : St V → ℝ) : ∀ j Q,
    (uw G d Ω ℓ)^[j] (fun Q => x * f Q) Q = x * (uw G d Ω ℓ)^[j] f Q
  | 0, Q => rfl
  | j + 1, Q => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← uw_smul, funext (uw_iter_smul x f j)]

theorem uw_sum {ι : Type} (s : Finset ι) (f : ι → St V → ℝ) (Q : St V) :
    uw G d Ω ℓ (fun Q => ∑ i ∈ s, f i Q) Q = ∑ i ∈ s, uw G d Ω ℓ (f i) Q := by
  simp only [uw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

theorem uw_iter_sum {ι : Type} (s : Finset ι) (f : ι → St V → ℝ) : ∀ j Q,
    (uw G d Ω ℓ)^[j] (fun Q => ∑ i ∈ s, f i Q) Q = ∑ i ∈ s, (uw G d Ω ℓ)^[j] (f i) Q
  | 0, Q => rfl
  | j + 1, Q => by
    simp only [Function.iterate_succ_apply']
    rw [← uw_sum, funext (uw_iter_sum s f j)]

/-- The walk on the conditional graph is part of the static walk. -/
theorem uw_le_sw (hΩ : IsOrd Ω) {f : St V → ℝ} (h : ∀ Q, 0 ≤ f Q) (Q : St V) :
    uw G d Ω ℓ f Q ≤ sw G d Ω f Q := by
  refine ord_sum_mono hΩ _ fun ρ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases h1 : Live ℓ (child G ρ Q u)
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, one_ne_zero⟩]
  · rw [ite_eq_right h1]; split_ifs <;> [exact h _; exact le_rfl]

theorem uw_iter_le_sw (hΩ : IsOrd Ω) {f : St V → ℝ} (h : ∀ Q, 0 ≤ f Q) :
    ∀ j Q, (uw G d Ω ℓ)^[j] f Q ≤ (sw G d Ω)^[j] f Q
  | 0, Q => le_rfl
  | j + 1, Q => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (uw_mono hΩ (uw_iter_le_sw hΩ h j) Q).trans (uw_le_sw hΩ (uw_iter_nonneg hΩ h j) Q)

/-- The walk loses no more than the number of slots allows. -/
theorem uw_le_of_le (hΩ : IsOrd Ω) (hd : 0 < d) {Q : St V} {D : ℕ} (hD : (slots G Q).card ≤ D)
    {f : St V → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ Q', Nontop G Q' → Live ℓ Q' → f Q' ≤ M) :
    uw G d Ω ℓ f Q ≤ D / d * M := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ord_sum_le hΩ _ fun ρ => ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hd'.le
  rw [sum_slots Q _ fun u hu => ite_eq_right (child_dead hu)]
  calc _ ≤ ∑ _u ∈ slots G Q, M := Finset.sum_le_sum fun u hu => by
        split_ifs with hl
        · exact h _ (child_nontop (Finset.mem_filter.1 hu).1) hl
        · exact hM
    _ = (slots G Q).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * M := by gcongr

/-! ## One step of the recursion -/

theorem lamC_pos (hd : 2 ≤ d) : 0 < lamC d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold lamC
  have : (0 : ℝ) < d - 1 := by linarith
  positivity

theorem d_mul_lamC_le (hd : 2 ≤ d) : d * lamC d ≤ 16 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < d - 1 := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := by push_cast at h; linarith
  have e : ((k + 1 : ℕ) : ℝ) * lamC (k + 1) = (1 + (k : ℝ)⁻¹) ^ k * (1 + (k : ℝ)⁻¹) ^ 2 := by
    unfold lamC
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    rw [show (k : ℝ) + 1 - 1 = k by ring, ← pow_add,
      show 1 + (k : ℝ)⁻¹ = (k + 1) / k by field_simp, div_pow, show k + 1 + 1 = k + 2 from rfl]
    rw [mul_div_assoc', ← pow_succ']
  rw [e]
  have h2 : (1 + (k : ℝ)⁻¹) ^ k ≤ 4 := by
    have h3 : 1 + (k : ℝ)⁻¹ ≤ Real.exp (k : ℝ)⁻¹ := by
      have := Real.add_one_le_exp (k : ℝ)⁻¹; linarith
    calc (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp (k : ℝ)⁻¹ ^ k := by gcongr
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul, mul_inv_cancel₀ (by linarith)]
      _ ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h4 : (1 + (k : ℝ)⁻¹) ^ 2 ≤ 4 := by
    have : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
    have h0 : 0 < (k : ℝ)⁻¹ := by positivity
    nlinarith
  calc _ ≤ (4 : ℝ) * 4 := by gcongr
    _ = 16 := by norm_num

/-- What the recursion and the squared contraction give at a nontop query. -/
structure StepFacts (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (c : ℝ) (ρ : Ord V) (Q : St V) :
    Prop where
  deficit : c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) ≤
    1 - d * pr G ℓ Q * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u)
  compare : 1 - d * pr G ℓ Q * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) ≤
    2 * (1 - ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u))

theorem Sys.mono {b b' : ℝ} (h : Sys G d ℓ b) (hb : b ≤ b') : Sys G d ℓ b' where
  two_le := h.two_le
  degree_le := h.degree_le
  nonneg := h.nonneg
  le v := (h.le v).trans (mul_le_mul_of_nonneg_right hb (lamC_pos h.two_le).le)

theorem pr_eq_par (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) (ρ : Ord V) (Q : St V) :
    pr G ℓ Q = par (cut ℓ Q.1 Q.2) (slots G Q) fun u => pr G ℓ (child G ρ Q u) := by
  rw [hW V G ℓ hℓ ρ Q]
  have : ∏ u ∈ G.neighborFinset Q.2, (1 - pr G ℓ (child G ρ Q u)) =
      ∏ u ∈ slots G Q, (1 - pr G ℓ (child G ρ Q u)) := by
    rw [slots, Finset.prod_filter]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases h : u ∈ Q.1
    · rw [ite_eq_right (not_not.2 h), pr_dead (child_dead h), sub_zero]
    · rw [ite_eq_left h]
  rw [par, this, par]

theorem par_le {ι : Type} {l : ℝ} (hl : 0 ≤ l) (s : Finset ι) {q : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ q i) (h1 : ∀ i ∈ s, q i ≤ 1) : par l s q ≤ l / (1 + l) := by
  have hp0 : 0 ≤ ∏ i ∈ s, (1 - q i) :=
    Finset.prod_nonneg fun i hi => by linarith [h1 i hi]
  have hp1 : ∏ i ∈ s, (1 - q i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => by linarith [h1 i hi]) fun i hi => by linarith [h0 i hi]
  unfold par
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hp1 hl]

theorem cut_le (hℓ : ∀ v, 0 ≤ ℓ v) (A : Finset V) (v : V) : cut ℓ A v ≤ ℓ v := by
  unfold cut; split_ifs <;> [exact hℓ v; exact le_rfl]

theorem pr_le_odds (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) :
    pr G ℓ Q ≤ ℓ Q.2 / (1 + ℓ Q.2) := by
  have h := pr_eq_par (G := G) hW hℓ (Fintype.equivFin V) Q
  have hc0 := cut_nonneg hℓ Q.1 Q.2
  rw [h]
  refine (par_le hc0 _ (fun _ _ => pr_nonneg hℓ _) fun _ _ => pr_le_one hℓ _).trans ?_
  have h1 := cut_le hℓ Q.1 Q.2
  have h2 := hℓ Q.2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem pr_le_lam (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : pr G ℓ Q ≤ ℓ Q.2 := by
  refine (pr_le_odds hW hℓ Q).trans (div_le_self (hℓ _) ?_)
  linarith [hℓ Q.2]

theorem Sys.le_lamC (hS : Sys G d ℓ 1) (v : V) : ℓ v ≤ lamC d := by
  simpa using hS.le v

theorem d_mul_pr_le (hW : WeitzRecursion) (hS : Sys G d ℓ 1) (Q : St V) : d * pr G ℓ Q ≤ 16 :=
  (mul_le_mul_of_nonneg_left ((pr_le_lam hW hS.nonneg Q).trans (hS.le_lamC _))
    (Nat.cast_nonneg d)).trans (d_mul_lamC_le hS.two_le)

theorem pr_le_qMax (hW : WeitzRecursion) (hS : Sys G d ℓ 1) (Q : St V) : pr G ℓ Q ≤ qMax d := by
  refine (pr_le_odds hW hS.nonneg Q).trans ?_
  have h0 := hS.nonneg Q.2
  have h1 := hS.le_lamC Q.2
  have h2 := lamC_pos hS.two_le
  have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h4 : ℓ Q.2 ≤ Real.exp 1 * lamC d := by nlinarith
  unfold qMax
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The constant of `SquaredContraction`, normalized to be at most one, gives `StepFacts`. -/
theorem exists_stepFacts (hW : WeitzRecursion) (hC : SquaredContraction) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
      (ℓ : V → ℝ), Sys G d ℓ 1 → ∀ (ρ : Ord V) (Q : St V), Nontop G Q →
        StepFacts G d ℓ c ρ Q := by
  obtain ⟨c, hc, h⟩ := hC
  refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, ?_⟩
  intro V _ _ G d ℓ hS ρ Q hQ
  have hl0 := cut_nonneg hS.nonneg Q.1 Q.2
  have hl1 := cut_le hS.nonneg Q.1 Q.2
  have hlam := lamC_pos hS.two_le
  obtain ⟨h1, h2, -⟩ := h d hS.two_le V (slots G Q) (card_slots_nontop hS.degree_le hQ)
    (cut ℓ Q.1 Q.2) (fun u => pr G ℓ (child G ρ Q u)) hl0 (hl1.trans (hS.le_lamC _))
    fun u _ => ⟨pr_nonneg hS.nonneg _, pr_le_qMax hW hS _⟩
  rw [← pr_eq_par hW hS.nonneg ρ Q] at h1 h2
  refine ⟨le_trans ?_ h1, h2⟩
  have h3 : cut ℓ Q.1 Q.2 / lamC d ≤ ℓ Q.2 / lamC d := by gcongr
  have h4 : ℓ Q.2 / lamC d ≤ 1 := (div_le_one hlam).2 (hS.le_lamC _)
  exact mul_le_mul (min_le_left _ _) (by linarith)
    (add_nonneg (sq_nonneg _) (by linarith)) hc.le

section Step

variable {c : ℝ} {ρ : Ord V} {Q : St V}

theorem StepFacts.sum_pr_le (h : StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c) (hS : Sys G d ℓ 1) :
    d * pr G ℓ Q * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) ≤ 1 := by
  have h1 := h.deficit
  have h4 : ℓ Q.2 / lamC d ≤ 1 := (div_le_one (lamC_pos hS.two_le)).2 (hS.le_lamC _)
  have : 0 ≤ c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) :=
    mul_nonneg hc (add_nonneg (sq_nonneg _) (by linarith))
  linarith

theorem sum_Kc_sq (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) (ρ : Ord V) :
    ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) ^ 2 =
      pr G ℓ Q * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ =>
    Real.sq_sqrt (mul_nonneg (pr_nonneg hℓ _) (pr_nonneg hℓ _))

/-- The square bound (4.5) at a nontop query. -/
theorem StepFacts.square (h : StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c) (hS : Sys G d ℓ 1)
    (b : V → ℝ) : (∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * b u) ^ 2 ≤
      (∑ u ∈ slots G Q, b u ^ 2) / d := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (slots G Q) (fun u => Kc G ℓ Q (child G ρ Q u)) b
  have h2 : ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) ^ 2 ≤ 1 / d := by
    rw [sum_Kc_sq hS.nonneg, le_div_iff₀ hd]
    have := h.sum_pr_le hc hS
    nlinarith
  refine h1.trans ?_
  rw [div_eq_mul_one_div, mul_comm (∑ u ∈ slots G Q, b u ^ 2)]
  exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem StepFacts.sum_Kc_le (h : StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c) (hS : Sys G d ℓ 1) :
    ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) ≤ 1 := by
  have h1 := h.compare
  have h2 := h.sum_pr_le hc hS
  linarith

end Step

/-! ## `WalkContraction` -/

theorem Zg_succ_slots (g : St V → ℝ) (j : ℕ) (Q : St V) : Zg G Ω ℓ g (j + 1) Q =
    ∑ ρ, Ω Q.2 ρ * ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * Zg G Ω ℓ g j (child G ρ Q u) := by
  rw [Zg]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [sum_slots Q _ fun u hu => by rw [Kc_dead (child_dead hu), zero_mul]]

/-- The first bound in (4.9), with the step facts as hypothesis. -/
theorem Zg_sq_le {c : ℝ} (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (g : St V → ℝ) :
    ∀ (j : ℕ) (Q : St V), Nontop G Q →
      Zg G Ω ℓ g j Q ^ 2 ≤ (uw G d Ω ℓ)^[j] (fun Q' => g Q' ^ 2) Q
  | 0, Q, _ => by
    rw [Zg, Function.iterate_zero, id_eq]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  | j + 1, Q, hQ => by
    rw [Zg_succ_slots, Function.iterate_succ_apply']
    refine (ord_sum_sq_le hΩ _ _).trans (ord_sum_mono hΩ _ fun ρ => ?_)
    rw [sum_slots Q _ fun u hu => ite_eq_right (child_dead hu)]
    refine ((hF ρ Q hQ).square hc hS _).trans
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (Nat.cast_nonneg d))
    split_ifs with hl
    · exact Zg_sq_le hc hS hΩ hF g j _ (child_nontop (Finset.mem_filter.1 hu).1)
    · rw [Zg_dead hl, zero_pow two_ne_zero]

theorem Z_zero_le_one (Q : St V) : Z G Ω ℓ 0 Q ≤ 1 := by
  rw [Z, Zg]; split_ifs <;> [exact le_rfl; exact zero_le_one]

theorem Z_nonneg (hΩ : IsOrd Ω) (j : ℕ) (Q : St V) : 0 ≤ Z G Ω ℓ j Q :=
  Zg_nonneg hΩ (fun _ => zero_le_one) j Q

theorem Z_succ_le {c : ℝ} (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) :
    ∀ (j : ℕ) (Q : St V), Nontop G Q → Z G Ω ℓ (j + 1) Q ≤ Z G Ω ℓ j Q
  | 0, Q, hQ => by
    by_cases hl : Live ℓ Q
    · rw [show Z G Ω ℓ 0 Q = 1 by rw [Z, Zg, ite_eq_left hl], Z, Zg_succ_slots]
      refine ord_sum_le hΩ _ fun ρ => le_trans (Finset.sum_le_sum fun u _ => ?_)
        ((hF ρ Q hQ).sum_Kc_le hc hS)
      exact mul_le_of_le_one_right (Kc_nonneg _ _) (Z_zero_le_one _)
    · simp only [Z, Zg_dead hl, le_refl]
  | j + 1, Q, _ => ord_sum_mono hΩ _ fun ρ => Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (Z_succ_le hc hS hΩ hF j _ (child_nontop hu)) (Kc_nonneg _ _)

theorem Z_antitone {c : ℝ} (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {Q : St V} (hQ : Nontop G Q) :
    Antitone fun j => Z G Ω ℓ j Q :=
  antitone_nat_of_succ_le fun j => Z_succ_le hc hS hΩ hF j Q hQ

theorem Z_le_one {c : ℝ} (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {Q : St V} (hQ : Nontop G Q) (j : ℕ) :
    Z G Ω ℓ j Q ≤ 1 :=
  (Z_antitone hc hS hΩ hF hQ (Nat.zero_le j)).trans (Z_zero_le_one Q)

/-- The first bound in (4.9), with the monotonicity of `Z_j`. -/
theorem walkContraction (h1 : WeitzRecursion) (h2 : SquaredContraction) : WalkContraction := by
  obtain ⟨c, hc, -, hF⟩ := exists_stepFacts h1 h2
  intro V _ _ G d ℓ Ω hS hΩ Q hQ
  have hF' := hF V G d ℓ hS
  exact ⟨fun g j => Zg_sq_le hc.le hS hΩ hF' g j Q hQ, fun j =>
    ⟨Z_nonneg hΩ _ Q, Z_succ_le hc.le hS hΩ hF' j Q hQ, Z_le_one hc.le hS hΩ hF' hQ j⟩⟩

end CriticalMixing.HardCoreUpper
