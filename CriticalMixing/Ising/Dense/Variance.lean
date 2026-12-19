import CriticalMixing.Ising.Dense.Trace

/-!
# Uniform covariance bound above the dense transition

No field restriction is imposed. Conditioning on any subset of vertices is allowed.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace CriticalMixing.IsingDense
open IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]
variable {b : ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

local notation "π" => pinLaw (fun _ => -b) G S τ g
local notation "Y" => localSpin (-b) G S τ g
local notation "m" => smean π

theorem lin_residual (a : V → ℝ) (i : V) :
    a i * mean π (fun x => (spin (x i) - Y i x) * (lin a x - mean π (lin a))) ≤
      4 * a i ^ 2 := by
  have h := residual_pair (b := b) (G := G) (S := S) (τ := τ) (g := g) i
    (fun x => lin a x - mean π (lin a)) (L := 2 * |a i|) fun x => by
      rw [sub_sub_sub_cancel_right, lin, lin, ← sum_sub_distrib, sum_eq_single i]
      · rw [update_self, ← mul_sub, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by rw [abs_spin, abs_spin]; norm_num)) (abs_nonneg _)
      · intro k _ hk; rw [update_of_ne hk, sub_self]
      · simp
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  nlinarith [sq_abs (a i)]

theorem var_lin_trace (a : V → ℝ) :
    variance π (lin a) ≤ (∑ i, a i ^ 2) * ((∑ i, variance π (Y i)) + 8) := by
  have hp : IsLaw π := pinLaw_isLaw
  let Z (x : V → Bool) := lin a x - mean π (lin a)
  let A (x : V → Bool) := ∑ i, a i * (Y i x - m i)
  let R (x : V → Bool) := ∑ i, a i * ((spin (x i) - Y i x) * Z x)
  have h1 (x : V → Bool) : Z x ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, (Y i x - m i) ^ 2) + 2 * R x := by
    have e : R x = (Z x - A x) * Z x := by
      have e' : Z x - A x = ∑ i, a i * (spin (x i) - Y i x) := by
        unfold Z A
        rw [mean_lin, lin, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [e', sum_mul]; simp only [R, mul_assoc]
    rw [e]
    have h : A x ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, (Y i x - m i) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq univ a fun i => Y i x - m i
    linarith [sq_nonneg (Z x - A x)]
  have h2 : mean π R ≤ 4 * ∑ i, a i ^ 2 := by
    unfold R
    rw [Shared.mean_sum π univ (fun i x => a i * ((spin (x i) - Y i x) * Z x)), Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Shared.mean_mul_left]
    exact lin_residual a i
  have h3 := Shared.mean_mono hp h1
  rw [Shared.mean_add, Shared.mean_mul_left, Shared.mean_mul_left,
    Shared.mean_sum π univ (fun i x => (Y i x - m i) ^ 2)] at h3
  have he (i : V) : mean π (fun x => (Y i x - m i) ^ 2) = variance π (Y i) := by
    rw [variance, local_mean i]; rfl
  simp_rw [he] at h3
  change mean π (fun x => Z x ^ 2) ≤ _
  linarith

/-- The covariance norm is at most `152 / δ` at gap `δ` from the spectral edge. -/
theorem var_lin_gap (hb : 0 ≤ b) (hsize : b * Fintype.card V ≤ 6) {δ : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ 1 - b * Fintype.card V / 2) (a : V → ℝ) :
    variance π (lin a) ≤ (152 / δ) * ∑ i, a i ^ 2 := by
  have h0 : 0 ≤ b * Fintype.card V := by positivity
  have htr := trace_conditional (G := G) (S := S) (τ := τ) (g := g) hb
  have hp : IsLaw π := pinLaw_isLaw
  have h1 : 0 ≤ ∑ i, variance π (Y i) := sum_nonneg fun i _ =>
    sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (sq_nonneg _)
  have h2 : δ * (∑ i, variance π (Y i)) ≤ 144 := by
    exact (mul_le_mul_of_nonneg_right hgap h1).trans (htr.trans (by nlinarith))
  refine (var_lin_trace a).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ hδ]
  linarith

end CriticalMixing.IsingDense
