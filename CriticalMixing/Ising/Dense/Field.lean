import CriticalMixing.Ising.Upper.Recursion.Marginal
import CriticalMixing.Ising.Upper.Influence.Scalar
import CriticalMixing.Shared.CompareBasic
import CriticalMixing.Core.Slow

/-!
# Conditional spins in a field

The residual after subtracting the conditional spin has zero expectation
against any function of the other sites. A single-site oscillation thus
bounds its pairing with an arbitrary function.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace CriticalMixing.IsingDense

open IsingUpper
variable {V : Type} [Fintype V] [DecidableEq V]

def field (b : ℝ) (G : SimpleGraph V) (g : V → ℝ) (i : V) (x : V → ℝ) : ℝ :=
  g i + ∑ j, toward (fun _ => b) G i j * x j

def localSpin (b : ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool)
    (g : V → ℝ) (i : V) (x : V → Bool) : ℝ :=
  if i ∈ S then spin (τ i) else Real.tanh (field b G g i (fun j => spin (x j)))

variable {b : ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

theorem field_update (b : ℝ) (G : SimpleGraph V) (g : V → ℝ) (i j : V) (x : V → Bool) (a : Bool) :
    field b G g i (fun k => spin (update x j a k)) - field b G g i (fun k => spin (x k)) =
      toward (fun _ => b) G i j * (spin a - spin (x j)) := by
  rw [field, field, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single j]
  · rw [update_self, mul_sub]
  · intro k _ hk; rw [update_of_ne hk, sub_self]
  · simp

theorem localSpin_update (i : V) (x : V → Bool) (a : Bool) :
    localSpin b G S τ g i (update x i a) = localSpin b G S τ g i x := by
  have h := field_update b G g i i x a
  simp [toward] at h
  simp only [localSpin, sub_eq_zero.mp h]

theorem localSpin_lip (i j : V) (x : V → Bool) (a : Bool) :
    |localSpin b G S τ g i (update x j a) - localSpin b G S τ g i x| ≤ 2 * |b| := by
  unfold localSpin
  split
  · rw [sub_self, abs_zero]; positivity
  · refine (Influence.tanh_lip _ _).trans ?_
    rw [field_update, abs_mul, toward]
    split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_spin, abs_spin]; norm_num))
        (abs_nonneg _)
    · simp

theorem abs_localSpin (i : V) (x : V → Bool) : |localSpin b G S τ g i x| ≤ 1 := by
  unfold localSpin
  split
  · exact (abs_spin _).le
  · exact (Real.abs_tanh_lt_one _).le

theorem weight_pair (b : ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ)
    {i : V} (hi : i ∉ S) (x : V → Bool) :
    ∃ C : ℝ, ∀ a : Bool, pinWeight (fun _ => b) G S τ g (update x i a) =
      C * Real.exp (spin a * field b G g i (fun j => spin (x j))) := by
  refine ⟨if Agree S x τ then Real.exp (energy (fun _ => b) (G.deleteIncidenceSet i) x +
    ∑ j ∈ univ.erase i, g j * spin (x j)) else 0, fun a => ?_⟩
  rw [pinWeight_update hi]
  split
  · rw [← Real.exp_add, ← Real.exp_add, field,
      ← add_sum_erase univ (fun j => toward (fun _ => b) G i j * spin (x j)) (mem_univ i)]
    congr 1
    have h : toward (fun _ => b) G i i = 0 := by simp [toward]
    simp only [h, zero_mul, zero_add, add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  · simp

theorem tanh_pair (h : ℝ) : Real.exp h * (1 - Real.tanh h) + Real.exp (-h) * (-1 - Real.tanh h) = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [Real.sinh_eq, Real.cosh_eq]
  ring

theorem residual_orthogonal (b : ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ)
    (i : V) (f : (V → Bool) → ℝ) (hf : ∀ x a, f (update x i a) = f x) :
    mean (pinLaw (fun _ => b) G S τ g)
      (fun x => (spin (x i) - localSpin b G S τ g i x) * f x) = 0 := by
  by_cases hi : i ∈ S
  · refine sum_eq_zero fun x _ => ?_
    by_cases h : Agree S x τ
    · simp [localSpin, hi, h i hi]
    · rw [pinLaw_eq_zero h, zero_mul]
  unfold mean
  apply (mul_eq_zero.mp (show 2 * _ = (0 : ℝ) from ?_)).resolve_left (by norm_num)
  rw [two_mul_sum_update i]
  refine sum_eq_zero fun x _ => ?_
  obtain ⟨C, hc⟩ := weight_pair b G S τ g hi x
  simp only [pinLaw, gibbs, hc, localSpin_update, hf, update_self]
  rw [localSpin, ite_eq_right hi]
  generalize field b G g i (fun j => spin (x j)) = t
  rw [show spin true = 1 from rfl, show spin false = -1 from rfl, one_mul, neg_one_mul]
  generalize (∑ y, pinWeight (fun _ => b) G S τ g y) = Z
  linear_combination (C / Z * f x) * tanh_pair t

end CriticalMixing.IsingDense
