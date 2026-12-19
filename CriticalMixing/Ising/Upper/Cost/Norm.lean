import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row and column sums of products of nonnegative matrices

`RowLe A a` says that the rows of `A` sum to at most `a`. A product `∏ (1 + A_e)` of nonnegative matrices
has row sums at most `1 / (1 - a)` when `∑ A_e` has row sums at most `a < 1`, see `rowLe_prod`. The
column sums are the row sums of the transpose, and `schur_test` turns both into an `ℓ²` bound.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Matrix

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- All entries are nonnegative. -/
def Nonneg (A : Matrix V V ℝ) : Prop := ∀ i j, 0 ≤ A i j

/-- Every row sums to at most `a`. -/
def RowLe (A : Matrix V V ℝ) (a : ℝ) : Prop := ∀ i, ∑ j, A i j ≤ a

namespace Nonneg

variable {A B : Matrix V V ℝ}

theorem one : Nonneg (1 : Matrix V V ℝ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> norm_num

theorem add (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A + B) := fun i j => add_nonneg (hA i j) (hB i j)

theorem mul (hA : Nonneg A) (hB : Nonneg B) : Nonneg (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

theorem smul {c : ℝ} (hc : 0 ≤ c) (hA : Nonneg A) : Nonneg (c • A) := fun i j =>
  mul_nonneg hc (hA i j)

theorem transpose (hA : Nonneg A) : Nonneg Aᵀ := fun i j => hA j i

theorem listSum {L : List (Matrix V V ℝ)} (h : ∀ A ∈ L, Nonneg A) : Nonneg L.sum := by
  induction L with
  | nil => intro i j; simp
  | cons A L ih =>
    rw [List.sum_cons]
    exact (h A (by simp)).add (ih fun B hB => h B (by simp [hB]))

theorem listProd {L : List (Matrix V V ℝ)} (h : ∀ A ∈ L, Nonneg A) :
    Nonneg (L.map (1 + ·)).prod := by
  induction L with
  | nil => simpa using one
  | cons A L ih =>
    rw [List.map_cons, List.prod_cons]
    exact (one.add (h A (by simp))).mul (ih fun B hB => h B (by simp [hB]))

end Nonneg

namespace RowLe

variable {A B : Matrix V V ℝ} {a b : ℝ}

theorem mono (h : RowLe A a) (hab : a ≤ b) : RowLe A b := fun i => (h i).trans hab

theorem one : RowLe (1 : Matrix V V ℝ) 1 := fun i => by simp [Matrix.one_apply]

theorem smul {c : ℝ} (hc : 0 ≤ c) (hA : RowLe A a) : RowLe (c • A) (c * a) := fun i => by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hA i) hc

theorem sum_mul_row (A B : Matrix V V ℝ) (i : V) :
    ∑ j, (A * B) i j = ∑ k, A i k * ∑ j, B k j := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mul (hA0 : Nonneg A) (hb : 0 ≤ b) (hA : RowLe A a) (hB : RowLe B b) :
    RowLe (A * B) (a * b) := fun i => by
  rw [sum_mul_row]
  calc ∑ k, A i k * ∑ j, B k j ≤ ∑ k, A i k * b :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (hA0 i k)
    _ = (∑ k, A i k) * b := by rw [Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) hb

end RowLe

/-- **A product with small total.** No commutation is needed. -/
theorem rowLe_prod {L : List (Matrix V V ℝ)} (h0 : ∀ A ∈ L, Nonneg A) {a : ℝ} (ha : a < 1)
    (hL : RowLe L.sum a) : RowLe (L.map (1 + ·)).prod (1 - a)⁻¹ := by
  have hB : 0 < (1 - a)⁻¹ := inv_pos.2 (by linarith)
  suffices h : ∀ i, ∑ j, ((L.map (1 + ·)).prod : Matrix V V ℝ) i j ≤ 1 + (1 - a)⁻¹ * ∑ j, L.sum i j by
    intro i
    refine (h i).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hL i) hB.le
    have h2 : 1 + (1 - a)⁻¹ * a = (1 - a)⁻¹ := by
      have : (1 - a) ≠ 0 := by linarith
      field_simp; ring
    linarith
  induction L with
  | nil => intro i; simp [Matrix.one_apply]
  | cons A L ih =>
    have hA := h0 A (by simp)
    have h0' : ∀ B ∈ L, Nonneg B := fun B hB => h0 B (by simp [hB])
    have e : ∀ i, ∑ j, (A :: L).sum i j = ∑ j, A i j + ∑ j, L.sum i j := fun i => by
      simp [List.sum_cons, Matrix.add_apply, Finset.sum_add_distrib]
    have hL' : RowLe L.sum a := fun i => by
      have := hL i
      rw [e] at this
      linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) => hA i j]
    have ih' := ih h0' hL'
    have hb : ∀ i, ∑ j, ((L.map (1 + ·)).prod : Matrix V V ℝ) i j ≤ (1 - a)⁻¹ := fun i => by
      refine (ih' i).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hL' i) hB.le
      have h2 : 1 + (1 - a)⁻¹ * a = (1 - a)⁻¹ := by
        have : (1 - a) ≠ 0 := by linarith
        field_simp; ring
      linarith
    intro i
    rw [List.map_cons, List.prod_cons, RowLe.sum_mul_row, e]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
    have h3 : ∑ k, A i k * ∑ j, ((L.map (1 + ·)).prod : Matrix V V ℝ) k j ≤ (∑ k, A i k) * (1 - a)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (hA i k)
    have h4 := ih' i
    rw [mul_add, mul_comm _ (∑ j, A i j)]
    linarith

/-- The same bound for the columns. -/
theorem colLe_prod {L : List (Matrix V V ℝ)} (h0 : ∀ A ∈ L, Nonneg A) {a : ℝ} (ha : a < 1)
    (hL : RowLe L.sumᵀ a) : RowLe (L.map (1 + ·)).prodᵀ (1 - a)⁻¹ := by
  have e1 : (L.map (1 + ·)).prodᵀ = ((L.reverse.map transpose).map (1 + ·)).prod := by
    rw [Matrix.transpose_list_prod, List.map_map, List.map_map, List.map_reverse]
    congr 2
    refine List.map_congr_left fun A _ => ?_
    simp
  have e2 : (L.reverse.map transpose).sum = L.sumᵀ := by
    rw [List.map_reverse, List.sum_reverse, Matrix.transpose_list_sum]
  rw [e1]
  refine rowLe_prod (fun A hA => ?_) ha (by rwa [e2])
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
  exact (h0 B (by simpa using hB)).transpose

/-- `1 / (1 - a)` is at most `exp (2 a)` for small `a`. -/
theorem inv_one_sub_le_exp {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : (1 - a)⁻¹ ≤ Real.exp (2 * a) := by
  have h2 : 1 + 2 * a ≤ Real.exp (2 * a) := by linarith [Real.add_one_le_exp (2 * a)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- **Schur's test.** -/
theorem schur_test {U : Matrix V V ℝ} (h0 : Nonneg U) {R C : ℝ} (hR0 : 0 ≤ R) (hR : RowLe U R)
    (hC : RowLe Uᵀ C) (a : V → ℝ) :
    ∑ i, (∑ j, U i j * a j) ^ 2 ≤ R * C * ∑ j, a j ^ 2 := by
  have h1 : ∀ i, (∑ j, U i j * a j) ^ 2 ≤ R * ∑ j, U i j * a j ^ 2 := fun i => by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset V) (f := fun j => U i j)
      (g := fun j => U i j * a j ^ 2) (r := fun j => U i j * a j) (fun j _ => h0 i j)
      (fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)) fun j _ => le_of_eq (by ring)
    exact h.trans (mul_le_mul_of_nonneg_right (hR i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (sq_nonneg _)))
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)

end CriticalMixing.IsingUpper.Cost
