import CriticalMixing.Ising.Dissipation
import CriticalMixing.Ising.Upper.Recursion.Covariance
import CriticalMixing.Shared.Moment

/-!
# Covariances at either critical interaction

The endpoint moment bounds the long paths, while the degree bound handles
the first O(√n) levels. Both estimates allow pins
and arbitrary additional fields.
-/
noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d Δ : ℕ} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

omit [DecidableEq V] in
theorem pathRow_sqrt [Nonempty V] (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (x : V) (N : ℕ) :
    ∑ z, Shared.pathWeight G d N x z ≤ 34 * √(Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hs : 1 ≤ √n := Real.one_le_sqrt.mpr hn
  let k := ⌈√n⌉₊
  have hk : √n ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < √n + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : ∀ z, Shared.pathWeight G d N x z ≤
      Shared.pathWeight G d k x z + 28 / ((k : ℝ) + 1) := by
    intro z
    have hh := Shared.pathTail hd hG x z (i := k+1) (by omega) N
    rw [Nat.cast_add, Nat.cast_one] at hh
    refine le_trans ?_ (add_le_add le_rfl hh)
    unfold Shared.pathWeight
    rw [← Finset.sum_union (show Disjoint (range (k + 1)) (Icc (k + 1) N) from
      disjoint_left.mpr fun j hj h => (mem_range.mp hj).not_ge (mem_Icc.mp h).1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_union, mem_range, mem_Icc] at hj ⊢
      omega
    · intro j _ _
      positivity
  refine (Finset.sum_le_sum (fun z _ => he z)).trans ?_
  rw [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have h2 : n * (28 / ((k : ℝ) + 1)) ≤ 28 * √n := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ n by linarith), mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg n)]
  have h3 := add_le_add (Influence.row_le hd hG k x) h2
  exact h3.trans (by change _ ≤ 34 * √n; linarith)

variable [Interaction]

theorem crit_row [Nonempty V] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ)
    (i : V) : ∑ j, |scov (critLaw Δ G S τ g) i j| ≤ 34 * √(Fintype.card V : ℝ) := by
  let d := Δ - 1
  have hd : 2 ≤ d := by unfold d; omega
  have he : Δ = d + 1 := by unfold d; omega
  have hb : Real.tanh (betaC Δ) = (d : ℝ)⁻¹ := by
    rw [tanh_betaC hΔ, show (d : ℝ) = Δ - (1 : ℝ) by
      unfold d; rw [Nat.cast_sub (by omega), Nat.cast_one]]
  refine le_trans ?_ (pathRow_sqrt hd (fun v => (G.degree_le_maxDegree v).trans
    (hG.trans_eq he)) i (Fintype.card V))
  refine Finset.sum_le_sum fun j _ => ?_
  refine (covariancePaths V (fun _ => signedBeta Δ) G (betaC Δ)
    (fun e => by rw [abs_signedBeta, abs_of_nonneg (betaC_nonneg hΔ)]) S τ g i j).trans ?_
  rw [hb, pathKernel, Shared.pathWeight]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)

theorem crit_variance [Nonempty V] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (a : V → ℝ) :
    variance (critLaw Δ G S τ g) (lin a) ≤
      34 * √(Fintype.card V : ℝ) * ∑ i, a i ^ 2 := by
  let p := critLaw Δ G S τ g
  have hp : IsLaw p := pinLaw_isLaw
  rw [variance_lin hp]
  have h1 : ∑ i, ∑ j, a i * a j * scov p i j ≤
      ∑ i, ∑ j, (a i ^ 2 * |scov p i j| / 2 + a j ^ 2 * |scov p j i| / 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [scov_comm p j i]
    have h2 : a i * a j * scov p i j ≤ |a i * a j| * |scov p i j| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 : |a i * a j| ≤ (a i ^ 2 + a j ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a i - a j), sq_nonneg (a i + a j)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (scov p i j))]
  refine h1.trans (le_of_eq_of_le (b := ∑ i, a i ^ 2 * ∑ j, |scov p i j|) ?_ ?_)
  · simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => a j ^ 2 * |scov p j i| / 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (34 * _)]
    exact mul_le_mul_of_nonneg_left (crit_row hΔ hG i) (sq_nonneg _)

end CriticalMixing.IsingUpper
