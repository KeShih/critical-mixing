import CriticalMixing.Statement
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Sym2

/-!
# The high-temperature expansion

For a finite set `E` of edges without loops and edge weights `τ`, the spin sum of
`X_u X_v ∏_{e ∈ E} (1 + τ_e x_e)` is `2^|V|` times the sum of `∏_{e ∈ F} τ_e` over the sets `F ⊆ E` whose vertices of
odd degree are `{u} Δ {v}`. The vertex set `W` of the edges is embedded in a larger set `V` of spins.

`sum_spin_pow` is adapted from `CriticalCounting/Ising/EvenSubgraph.lean` (`sum_prod_spin_pow`).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The degree of `z` in the edge set `F`. -/
def deg (F : Finset (Sym2 W)) (z : W) : ℕ := #{e ∈ F | z ∈ e}

/-- The vertices of odd degree in `F` are `{u} Δ {v}`. -/
def Par (F : Finset (Sym2 W)) (u v : W) : Prop :=
  ∀ z, Even (deg F z + (if z = u then 1 else 0) + if z = v then 1 else 0)

instance (F : Finset (Sym2 W)) (u v : W) : Decidable (Par F u v) := Fintype.decidableForallFintype

/-- The product of the two spins of an edge. -/
def es (x : W → Bool) : Sym2 W → ℝ :=
  Sym2.lift ⟨fun a b => spin (x a) * spin (x b), fun _ _ => mul_comm _ _⟩

@[simp] lemma es_mk (x : W → Bool) (a b : W) : es x s(a, b) = spin (x a) * spin (x b) := rfl

lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

lemma abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]

lemma spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

lemma es_eq_or (x : W → Bool) (e : Sym2 W) : es x e = 1 ∨ es x e = -1 := by
  induction e with
  | _ a b => rw [es_mk]; cases x a <;> cases x b <;> norm_num [spin]

lemma deg_empty (z : W) : deg (∅ : Finset (Sym2 W)) z = 0 := by simp [deg]

lemma deg_insert {v w : W} (hvw : v ≠ w) {F : Finset (Sym2 W)} (he : s(v, w) ∉ F) (z : W) :
    deg (insert s(v, w) F) z = deg F z + ((if z = v then 1 else 0) + if z = w then 1 else 0) := by
  unfold deg
  rw [filter_insert]
  by_cases h1 : z = v
  · subst h1
    rw [ite_eq_left (by simp), card_insert_of_notMem (by simp [he])]
    simp [hvw]
  · by_cases h2 : z = w
    · subst h2
      rw [ite_eq_left (by simp), card_insert_of_notMem (by simp [he])]
      simp [h1]
    · rw [ite_eq_right (by simp [h1, h2])]
      simp [h1, h2]

/-- Adding the edge `vw` moves the end `v` to `w`. -/
lemma par_insert {u v w : W} (hvw : v ≠ w) {F : Finset (Sym2 W)} (he : s(v, w) ∉ F) :
    Par (insert s(v, w) F) u v ↔ Par F u w := by
  unfold Par
  refine forall_congr' fun z => ?_
  rw [deg_insert hvw he]
  generalize (if z = v then 1 else 0) = a
  generalize (if z = w then 1 else 0) = b
  generalize (if z = u then 1 else 0) = c
  rw [show deg F z + (a + b) + c + a = deg F z + c + b + 2 * a by ring]
  simp [Nat.even_add]

lemma prod_es (x : W → Bool) (F : Finset (Sym2 W)) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∏ e ∈ F, es x e = ∏ z, spin (x z) ^ deg F z := by
  induction F using Finset.induction_on with
  | empty => simp [deg_empty]
  | insert e F he ih =>
    induction e with
    | _ a b =>
      have hab : a ≠ b := by simpa using hF _ (mem_insert_self _ _)
      rw [prod_insert he, ih fun e h => hF e (mem_insert_of_mem h)]
      simp_rw [deg_insert hab he, pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero]
      simp [mul_comm]

/-- The average of a product of powers of independent fair spins. -/
lemma sum_spin_pow (d : V → ℕ) :
    ∑ σ : V → Bool, ∏ x, spin (σ x) ^ d x
      = if ∀ x, Even (d x) then (2 : ℝ) ^ Fintype.card V else 0 := by
  rw [← Fintype.prod_sum (fun x b => spin b ^ d x)]
  have h1 : ∀ x, ∑ b : Bool, spin b ^ d x = if Even (d x) then (2 : ℝ) else 0 := by
    intro x
    rcases Nat.even_or_odd (d x) with h | h
    · simp [spin, h, h.neg_one_pow, one_add_one_eq_two]
    · simp [spin, Nat.not_even_iff_odd.mpr h, h.neg_one_pow]
  simp_rw [h1]
  rw [Fintype.prod_ite_zero, prod_const, card_univ]

lemma sum_spin_pow_emb (ι : W ↪ V) (d : W → ℕ) :
    ∑ σ : V → Bool, ∏ z, spin (σ (ι z)) ^ d z
      = if ∀ z, Even (d z) then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h : ∀ σ : V → Bool, ∏ z, spin (σ (ι z)) ^ d z
      = ∏ x, spin (σ x) ^ Function.extend ι d 0 x := by
    intro σ
    rw [← prod_subset (subset_univ (univ.map ι)), prod_map]
    · exact prod_congr rfl fun z _ => by rw [ι.injective.extend_apply]
    · intro x _ hx
      rw [Function.extend_apply' _ _ _ (by simpa using hx)]
      simp
  simp_rw [h, sum_spin_pow]
  refine if_congr ⟨fun H z => ?_, fun H x => ?_⟩ rfl rfl
  · simpa [ι.injective.extend_apply] using H (ι z)
  · by_cases hx : ∃ z, ι z = x
    · obtain ⟨z, rfl⟩ := hx
      simpa [ι.injective.extend_apply] using H z
    · rw [Function.extend_apply' _ _ _ hx]; simp

/-- **High-temperature expansion** of a two-point sum. -/
theorem expansion (ι : W ↪ V) (E : Finset (Sym2 W)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (τ : Sym2 W → ℝ) (u v : W) :
    ∑ σ : V → Bool, spin (σ (ι u)) * spin (σ (ι v)) * ∏ e ∈ E, (1 + τ e * es (σ ∘ ι) e)
      = 2 ^ Fintype.card V * ∑ F ∈ E.powerset, if Par F u v then ∏ e ∈ F, τ e else 0 := by
  have h : ∀ σ : V → Bool,
      spin (σ (ι u)) * spin (σ (ι v)) * ∏ e ∈ E, (1 + τ e * es (σ ∘ ι) e)
        = ∑ F ∈ E.powerset, (∏ e ∈ F, τ e) * ∏ z, spin (σ (ι z)) ^
            (deg F z + (if z = u then 1 else 0) + if z = v then 1 else 0) := by
    intro σ
    rw [prod_one_add, mul_sum]
    refine sum_congr rfl fun F hF => ?_
    rw [prod_mul_distrib, prod_es _ _ fun e he => hE e (mem_powerset.1 hF he)]
    simp_rw [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero]
    simp only [prod_ite_eq', mem_univ, ite_true, Function.comp]
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_spin_pow_emb ι]
  by_cases hP : Par F u v
  · rw [ite_eq_left hP, ite_eq_left (show ∀ z, _ from hP), mul_comm]
  · rw [ite_eq_right hP, ite_eq_right (show ¬ ∀ z, _ from hP)]; simp

end CriticalMixing.IsingLower
