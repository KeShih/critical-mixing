import CriticalMixing.Ising.Dense.Field
import CriticalMixing.Ising.Upper.LogPartition

/-!
# Two estimates for dense antiferromagnets

The positive spectral edge of the negative adjacency matrix is at most half
the number of vertices. The total residual contribution is bounded by the
sum of the squared couplings, uniformly in external fields and pins.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace CriticalMixing.IsingDense

open IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]
variable {b : ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

/-- The local matrix of couplings, with negative sign. -/
def K (b : ℝ) (G : SimpleGraph V) (i j : V) := toward (fun _ => -b) G i j

omit [Fintype V] [DecidableEq V] in
theorem abs_K (hb : 0 ≤ b) (G : SimpleGraph V) (i j : V) : |K b G i j| ≤ b := by
  rw [K, toward]; split <;> simp [abs_of_nonneg hb, hb]

omit [DecidableEq V] in
theorem negative_adjacency (hb : 0 ≤ b) (G : SimpleGraph V) (x : V → ℝ) :
    ∑ i, x i * (∑ j, K b G i j * x j) ≤
      (b * Fintype.card V / 2) * ∑ i, x i ^ 2 := by
  have hh (i j : V) :
      2 * (x i * (K b G i j * x j)) ≤ b * (|x i| * |x j| - x i * x j) := by
    have h1 := le_abs_self (x i * x j)
    have h2 := neg_le_abs (x i * x j)
    rw [abs_mul] at h1 h2
    unfold K toward
    split
    · linarith [mul_le_mul_of_nonneg_left h2 hb]
    · linarith [mul_le_mul_of_nonneg_left h1 hb]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hh i j
  simp only [← Finset.mul_sum, sum_sub_distrib, ← Finset.sum_mul] at h
  have hc : (∑ i, |x i|) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, x i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ)) (fun i => |x i|)
  have hn := mul_nonneg hb (sq_nonneg (∑ i, x i))
  linarith [mul_le_mul_of_nonneg_left hc hb]

theorem tanh_slope (x y : ℝ) :
    (Real.tanh x - Real.tanh y) ^ 2 ≤ (Real.tanh x - Real.tanh y) * (x - y) := by
  rcases le_total y x with h | h
  · have h0 := sub_nonneg.mpr (Influence.tanh_mono' h)
    have h1 := Influence.tanh_lip x y
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)] at h1
    rw [sq]; exact mul_le_mul_of_nonneg_left h1 h0
  · have h0 := sub_nonneg.mpr (Influence.tanh_mono' h)
    have h1 := Influence.tanh_lip y x
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)] at h1
    linarith [mul_le_mul_of_nonneg_left h1 h0]

local notation "π" => pinLaw (fun _ => -b) G S τ g
local notation "Y" => localSpin (-b) G S τ g

theorem local_mean (i : V) : mean π (Y i) = smean π i := by
  have he := residual_orthogonal (-b) G S τ g i (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one, Shared.mean_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem residual_pair (i : V) (f : (V → Bool) → ℝ) {L : ℝ}
    (h : ∀ x, |f (update x i true) - f x| ≤ L) :
    |mean π (fun x => (spin (x i) - Y i x) * f x)| ≤ 2 * L := by
  have hp : IsLaw π := pinLaw_isLaw
  have h0 := residual_orthogonal (-b) G S τ g i (fun x => f (update x i true)) (by simp)
  rw [← sub_zero (mean _ _), ← h0, ← Shared.mean_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x, π x * (2 * L) := by
          refine sum_le_sum fun x _ => ?_
          beta_reduce
          rw [abs_mul, abs_of_nonneg (hp.nonneg x), ← mul_sub, abs_mul, abs_sub_comm (f x)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (h x) (abs_nonneg _) (by norm_num))
            (hp.nonneg x)
          have hY : |Y i x| ≤ 1 := abs_localSpin i x
          exact (abs_sub _ _).trans (by linarith [abs_spin (x i)])
    _ = _ := by rw [← sum_mul, hp.sum_eq_one, one_mul]

theorem local_residual (hb : 0 ≤ b) (i j : V) :
    K b G i j * mean π (fun x => (spin (x j) - Y j x) * Y i x) ≤ 4 * b ^ 2 := by
  have h := residual_pair (b := b) (G := G) (S := S) (τ := τ) (g := g) j (Y i)
    (L := 2 * b) fun x => by
      simpa only [abs_neg, abs_of_nonneg hb] using
        (localSpin_lip (b := -b) (G := G) (S := S) (τ := τ) (g := g) i j x true)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (abs_K hb G i j) h (abs_nonneg _) hb).trans (le_of_eq (by ring))

end CriticalMixing.IsingDense
