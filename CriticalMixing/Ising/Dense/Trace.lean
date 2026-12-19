import CriticalMixing.Ising.Dense.Quadratic

/-! # The trace of the covariance of the conditional means -/

noncomputable section
open Finset
open scoped Classical

namespace CriticalMixing.IsingDense
open IsingUpper

section Algebra

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem var_le_shift (hp : IsLaw p) (f : Ω → ℝ) (t : ℝ) :
    variance p f ≤ mean p (fun x => (f x - t) ^ 2) := by
  rw [variance_eq hp]
  simp only [sub_sq, Shared.mean_add, Shared.mean_sub, Shared.mean_mul_right,
    Shared.mean_mul_left, Shared.mean_const hp]
  change mean p (fun x => f x ^ 2) - _ ≤ _
  linarith [sq_nonneg (mean p f - t)]

theorem center_identity (hp : IsLaw p) (f X Y : Ω → ℝ) (h : mean p Y = mean p X) (t : ℝ) :
    mean p (fun x => (f x - t) * (X x - mean p X)) =
      mean p (fun x => (f x - mean p f) * (Y x - mean p X)) +
      mean p (fun x => (X x - Y x) * f x) := by
  have e : ∀ x, (X x - Y x) * f x = f x * X x - f x * Y x := fun x => by ring
  simp only [e, sub_mul, mul_sub, Shared.mean_sub, Shared.mean_mul_left,
    Shared.mean_mul_right, Shared.mean_const hp, h]
  ring

end Algebra

variable {V : Type} [Fintype V] [DecidableEq V]
variable {b : ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

local notation "π" => pinLaw (fun _ => -b) G S τ g
local notation "Y" => localSpin (-b) G S τ g
local notation "m" => smean π

def baseSpin (b : ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) (i : V) :=
  if i ∈ S then spin (τ i)
  else Real.tanh (field (-b) G g i (smean (pinLaw (fun _ => -b) G S τ g)))

local notation "y₀" => baseSpin b G S τ g

theorem pointwise_slope (i : V) (x : V → Bool) :
    (Y i x - y₀ i) ^ 2 ≤ (Y i x - y₀ i) * ∑ j, K b G i j * (spin (x j) - m j) := by
  have he : ∑ j, K b G i j * (spin (x j) - m j) =
      field (-b) G g i (fun j => spin (x j)) - field (-b) G g i m := by
    simp only [K, field, mul_sub, sum_sub_distrib, add_sub_add_left_eq_sub]
  rw [he]
  simp only [localSpin, baseSpin]
  split
  · simp
  · exact tanh_slope _ _

theorem var_row (hb : 0 ≤ b) (i : V) :
    variance π (Y i) ≤
      mean π (fun x => (Y i x - m i) * ∑ j, K b G i j * (Y j x - m j)) +
        Fintype.card V * (4 * b ^ 2) := by
  have hp : IsLaw π := pinLaw_isLaw
  refine (var_le_shift hp (Y i) (y₀ i)).trans ((Shared.mean_mono hp (pointwise_slope i)).trans ?_)
  have he : ∀ (f : (V → Bool) → ℝ) (H : V → (V → Bool) → ℝ),
      mean π (fun x => f x * ∑ j, K b G i j * H j x) =
        ∑ j, K b G i j * mean π (fun x => f x * H j x) := by
    intro f H
    simp only [Finset.mul_sum, mul_left_comm (f _) (K _ _ _ _)]
    rw [Shared.mean_sum π univ (fun j x => K b G i j * (f x * H j x))]
    simp_rw [Shared.mean_mul_left]
  rw [he (fun x => Y i x - y₀ i) (fun j x => spin (x j) - m j),
      he (fun x => Y i x - m i) (fun j x => Y j x - m j)]
  have hc : (Fintype.card V : ℝ) * (4 * b ^ 2) = ∑ _ : V, 4 * b ^ 2 := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := center_identity hp (Y i) (fun x => spin (x j)) (Y j) (local_mean j) (y₀ i)
  rw [local_mean i] at h
  change mean π (fun x => (Y i x - y₀ i) * (spin (x j) - m j)) =
      mean π (fun x => (Y i x - m i) * (Y j x - m j)) +
        mean π (fun x => (spin (x j) - Y j x) * Y i x) at h
  rw [h, mul_add]
  exact add_le_add le_rfl (local_residual hb i j)

theorem trace_conditional (hb : 0 ≤ b) :
    (1 - b * Fintype.card V / 2) * (∑ i, variance π (Y i)) ≤ 4 * (b * Fintype.card V) ^ 2 := by
  have hp : IsLaw π := pinLaw_isLaw
  have hc : mean π (fun x => ∑ i, (Y i x - m i) ^ 2) = ∑ i, variance π (Y i) := by
    rw [Shared.mean_sum π univ (fun i x => (Y i x - m i) ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    rw [variance, local_mean i]
    rfl
  have h := Shared.mean_mono hp fun x => negative_adjacency hb G (fun i => Y i x - m i)
  rw [Shared.mean_mul_left, hc,
    Shared.mean_sum π univ (fun i x => (Y i x - m i) * ∑ j, K b G i j * (Y j x - m j))] at h
  have h' := sum_le_sum (s := univ) fun i _ => var_row (G := G) (S := S) (τ := τ) (g := g) hb i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h'
  linarith

end CriticalMixing.IsingDense
