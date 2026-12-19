import CriticalMixing.Ising.Upper.Setup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One cutoff for all paths

`Mono f g` says that `f F = ∑ x, c x * 1{W x ⊆ F}` and `g l = ∑ x, c x * 1{k x ≤ l}` for the same finite
family of nonnegative coefficients `c x`, vertex sets `W x` and lengths `k x` with `k x + 1 ≤ |W x|`. The
relation is closed under sums and products, whatever the overlaps of the sets `W x`. If the average of
`1{W ⊆ F}` is at most `c₀ s ^ k` then the average of `f` is at most the average of `c₀ g L` for a single
geometric cutoff `L`, see `Mono.average`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A dependence on the free set `F`, and the same expression in the full graph with a cutoff. -/
def Mono (f : Finset V → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (W : ι → Finset V) (k : ι → ℕ),
    (∀ x, 0 ≤ c x) ∧ (∀ x, k x + 1 ≤ (W x).card) ∧
      (∀ F, f F = ∑ x, c x * if W x ⊆ F then 1 else 0) ∧ ∀ l, g l = ∑ x, c x * if k x ≤ l then 1 else 0

namespace Mono

theorem atom (c : ℝ) (hc : 0 ≤ c) (W : Finset V) (k : ℕ) (h : k + 1 ≤ W.card) :
    Mono (fun F => c * if W ⊆ F then 1 else 0) fun l => c * if k ≤ l then 1 else 0 :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => W, fun _ => k, fun _ => hc, fun _ => h,
    fun F => by simp, fun l => by simp⟩

theorem zero : Mono (V := V) (fun _ => 0) fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => ∅, fun _ => 0, fun x => x.elim, fun x => x.elim,
    fun F => by simp, fun l => by simp⟩

theorem add {f f' : Finset V → ℝ} {g g' : ℕ → ℝ} (h : Mono f g) (h' : Mono f' g') :
    Mono (fun F => f F + f' F) fun l => g l + g' l := by
  obtain ⟨ι, _, c, W, k, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', _, c', W', k', h1', h2', h3', h4'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim W W', Sum.elim k k', ?_, ?_, ?_, ?_⟩
  · rintro (x | x); exacts [h1 x, h1' x]
  · rintro (x | x); exacts [h2 x, h2' x]
  · intro F; beta_reduce; rw [h3, h3', Fintype.sum_sum_type]; rfl
  · intro l; beta_reduce; rw [h4, h4', Fintype.sum_sum_type]; rfl

theorem mul {f f' : Finset V → ℝ} {g g' : ℕ → ℝ} (h : Mono f g) (h' : Mono f' g') :
    Mono (fun F => f F * f' F) fun l => g l * g' l := by
  obtain ⟨ι, _, c, W, k, h1, h2, h3, h4⟩ := h
  obtain ⟨ι', _, c', W', k', h1', h2', h3', h4'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun x => c x.1 * c' x.2, fun x => W x.1 ∪ W' x.2,
    fun x => max (k x.1) (k' x.2), fun x => mul_nonneg (h1 _) (h1' _), fun x => ?_, fun F => ?_,
    fun l => ?_⟩
  · beta_reduce
    rcases max_cases (k x.1) (k' x.2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (h2 _).trans (Finset.card_le_card Finset.subset_union_left)
    · exact (h2' _).trans (Finset.card_le_card Finset.subset_union_right)
  · beta_reduce
    rw [h3, h3', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.union_subset_iff]
    by_cases a : W x ⊆ F <;> by_cases b : W' y ⊆ F <;> simp [a, b]
  · beta_reduce
    rw [h4, h4', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [max_le_iff]
    by_cases a : k x ≤ l <;> by_cases b : k' y ≤ l <;> simp [a, b]

theorem const_mul {f : Finset V → ℝ} {g : ℕ → ℝ} (h : Mono f g) {a : ℝ} (ha : 0 ≤ a) :
    Mono (fun F => a * f F) fun l => a * g l := by
  obtain ⟨ι, _, c, W, k, h1, h2, h3, h4⟩ := h
  exact ⟨ι, inferInstance, fun x => a * c x, W, k, fun x => mul_nonneg ha (h1 x), h2,
    fun F => by beta_reduce; rw [h3, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring,
    fun l => by beta_reduce; rw [h4, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring⟩

theorem sum {κ : Type*} (I : Finset κ) {f : κ → Finset V → ℝ} {g : κ → ℕ → ℝ}
    (h : ∀ x ∈ I, Mono (f x) (g x)) :
    Mono (fun F => ∑ x ∈ I, f x F) fun l => ∑ x ∈ I, g x l := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- The geometric law of the cutoff. -/
theorem hasSum_cutoff {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (k : ℕ) :
    HasSum (fun l : ℕ => (1 - s) * s ^ l * if k ≤ l then 1 else 0) (s ^ k) := by
  have h := ((hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - s) * s ^ k))
  rw [show (1 - s) * s ^ k * (1 - s)⁻¹ = s ^ k by
    have : 1 - s ≠ 0 := by linarith
    field_simp] at h
  refine (hasSum_nat_add_iff' k).1 ?_
  have e : ∑ l ∈ range k, (1 - s) * s ^ l * (if k ≤ l then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl => by rw [ite_eq_right (by simpa using hl), mul_zero]
  rw [e, sub_zero]
  refine h.congr_fun fun l => ?_
  rw [ite_eq_left (Nat.le_add_left k l), pow_add]; ring

/-- **One random cutoff.** The weights `b S` may depend on the pinned set `S`. -/
theorem average {f : Finset V → ℝ} {g : ℕ → ℝ} (h : Mono f g) {s c₀ : ℝ} (h0 : 0 ≤ s) (h1 : s < 1)
    (b : Finset V → ℝ)
    (hb : ∀ (W : Finset V) (k : ℕ), k + 1 ≤ W.card →
      ∑ S, b S * (if W ⊆ Sᶜ then 1 else 0) ≤ c₀ * s ^ k) :
    ∃ T : ℝ, HasSum (fun l : ℕ => (1 - s) * s ^ l * g l) T ∧ ∑ S, b S * f Sᶜ ≤ c₀ * T := by
  obtain ⟨ι, _, c, W, k, e1, e2, e3, e4⟩ := h
  refine ⟨∑ x, c x * s ^ k x, ?_, ?_⟩
  · have := hasSum_sum (s := (univ : Finset ι)) fun x _ =>
      (hasSum_cutoff h0 h1 (k x)).mul_left (c x)
    refine this.congr_fun fun l => ?_
    rw [e4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · simp_rw [e3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (hb (W x) (k x) (e2 x)) (e1 x)
    calc ∑ S, b S * (c x * if W x ⊆ Sᶜ then 1 else 0)
        = c x * ∑ S, b S * (if W x ⊆ Sᶜ then 1 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      _ ≤ _ := this
      _ = _ := by ring

end Mono

/-- The moment of the cutoff. -/
theorem moment_cutoff {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (m : ℕ) {f : ℕ → ℝ} {C T : ℝ} (hC : 0 ≤ C)
    (hf : ∀ l, f l ≤ C * ((l : ℝ) + 1) ^ m)
    (hT : HasSum (fun l : ℕ => (1 - s) * s ^ l * f l) T) :
    T ≤ C * m.factorial / (1 - s) ^ m := by
  have hs : 0 < 1 - s := by linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one m (r := s)
    (by rwa [Real.norm_of_nonneg h0])).mul_left (C * m.factorial * (1 - s))
  refine (hasSum_le (fun l => ?_) hT h).trans (le_of_eq ?_)
  · have e : ((l : ℝ) + 1) ^ m ≤ m.factorial * ((l + m).choose m : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.add_descFactorial_eq_ascFactorial]
      exact_mod_cast Nat.pow_succ_le_ascFactorial (l + 1) m
    calc (1 - s) * s ^ l * f l ≤ (1 - s) * s ^ l * (C * (m.factorial * ((l + m).choose m : ℝ))) :=
          mul_le_mul_of_nonneg_left ((hf l).trans (mul_le_mul_of_nonneg_left e hC)) (by positivity)
      _ = _ := by ring
  · rw [pow_succ]; field_simp

end CriticalMixing.IsingUpper.Cost
