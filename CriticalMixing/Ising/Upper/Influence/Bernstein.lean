import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Deviations of functions of independent coins

`coin u A B` is the probability that exactly the sites of `B ⊆ A` are chosen when each site of `A` is chosen
independently with probability `u`, and `coinE u A f` is the mean of `f`. If a function changes by at most
`a z` when the choice at `z` changes, then

* `coinE_exp_le`: `E exp (s f) ≤ exp (s E f + s² u ∑ a_z²)` whenever `|s| a_z ≤ 1`;
* `coin_upper_exp`: `P(f ≥ E f + r) ≤ exp (-s r + s² u ∑ a_z²)` for such `s ≥ 0`;
* `coin_upper`, `coin_two_sided`: the Bernstein bounds with exponent `-r² / (4 (u ∑ a_z² + b r))`, which is
  (7.12) of the hard-core paper with `c = 1 / 4`.

This file does not depend on the Ising model.
-/

noncomputable section

open Finset

namespace CriticalMixing

variable {V : Type*} [DecidableEq V]

/-- The probability that the chosen sites of `A` are exactly those of `B`. -/
def coin (u : ℝ) (A B : Finset V) : ℝ := ∏ v ∈ A, if v ∈ B then u else 1 - u

/-- The mean of `f` over the random subset of `A`. -/
def coinE (u : ℝ) (A : Finset V) (f : Finset V → ℝ) : ℝ := ∑ B ∈ A.powerset, coin u A B * f B

theorem coin_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (A B : Finset V) : 0 ≤ coin u A B :=
  Finset.prod_nonneg fun v _ => by split_ifs <;> linarith

theorem coin_insert_of_notMem {u : ℝ} {A B : Finset V} {z : V} (hz : z ∉ A) (hB : B ⊆ A) :
    coin u (insert z A) B = (1 - u) * coin u A B := by
  unfold coin
  rw [Finset.prod_insert hz, ite_eq_right fun h => hz (hB h)]

theorem coin_insert_insert {u : ℝ} {A B : Finset V} {z : V} (hz : z ∉ A) :
    coin u (insert z A) (insert z B) = u * coin u A B := by
  unfold coin
  rw [Finset.prod_insert hz, ite_eq_left (mem_insert_self _ _)]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have : v ≠ z := fun h => hz (h ▸ hv)
  simp [this]

/-- Averaging over one site first. -/
theorem coinE_insert {u : ℝ} {A : Finset V} {z : V} (hz : z ∉ A) (f : Finset V → ℝ) :
    coinE u (insert z A) f = coinE u A fun B => (1 - u) * f B + u * f (insert z B) := by
  unfold coinE
  rw [Finset.sum_powerset_insert hz, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [coin_insert_of_notMem hz (mem_powerset.1 hB), coin_insert_insert hz]
  ring

theorem coinE_mono {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {A : Finset V} {f g : Finset V → ℝ}
    (h : ∀ B ⊆ A, f B ≤ g B) : coinE u A f ≤ coinE u A g :=
  Finset.sum_le_sum fun B hB =>
    mul_le_mul_of_nonneg_left (h B (mem_powerset.1 hB)) (coin_nonneg h0 h1 _ _)

theorem coinE_const_mul (u c : ℝ) (A : Finset V) (f : Finset V → ℝ) :
    coinE u A (fun B => c * f B) = c * coinE u A f := by
  unfold coinE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem coinE_add (u : ℝ) (A : Finset V) (f g : Finset V → ℝ) :
    coinE u A (fun B => f B + g B) = coinE u A f + coinE u A g := by
  unfold coinE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem coinE_neg (u : ℝ) (A : Finset V) (f : Finset V → ℝ) :
    coinE u A (fun B => -f B) = -coinE u A f := by
  unfold coinE; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem coinE_const (u c : ℝ) (A : Finset V) : coinE u A (fun _ => c) = c := by
  induction A using Finset.induction_on with
  | empty => simp [coinE, coin]
  | insert z A hz ih =>
    rw [coinE_insert hz]
    convert ih using 2
    funext B; ring

/-- The exponential moment of one centered coin. -/
theorem two_point_exp_le {u s x a : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hx : |x| ≤ a)
    (hs : |s| * a ≤ 1) (y : ℝ) :
    (1 - u) * Real.exp (s * y) + u * Real.exp (s * (y + x)) ≤
      Real.exp (s * ((1 - u) * y + u * (y + x)) + s ^ 2 * u * a ^ 2) := by
  have hsx : |s * x| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hx (abs_nonneg s)).trans hs
  have e1 : s * y = s * ((1 - u) * y + u * (y + x)) + -(u * (s * x)) := by ring
  have e2 : s * (y + x) = s * ((1 - u) * y + u * (y + x)) + (1 - u) * (s * x) := by ring
  rw [Real.exp_add (s * ((1 - u) * y + u * (y + x)))]
  conv_lhs => rw [e1, e2, Real.exp_add, Real.exp_add]
  rw [show ∀ p q r : ℝ, (1 - u) * (p * q) + u * (p * r) = p * ((1 - u) * q + u * r) from
    fun _ _ _ => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  obtain ⟨l1, l2⟩ := abs_le.1 hsx
  have b1 : |-(u * (s * x))| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (s * x)]
  have b2 : |(1 - u) * (s * x)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]; nlinarith [abs_nonneg (s * x)]
  have c1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le b1)).2
  have c2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le b2)).2
  have hxa : x ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
  have c3 : (1 - u) * Real.exp (-(u * (s * x))) + u * Real.exp ((1 - u) * (s * x)) ≤
      1 + u * (1 - u) * (s * x) ^ 2 := by nlinarith
  refine c3.trans (le_trans ?_ (Real.add_one_le_exp _))
  have c4 : u * (1 - u) * (s * x) ^ 2 ≤ s ^ 2 * u * a ^ 2 := by
    have : u * (1 - u) * (s * x) ^ 2 ≤ u * (s * x) ^ 2 := by nlinarith [mul_nonneg h0 (sq_nonneg (s * x)), mul_nonneg h0 (mul_nonneg h0 (sq_nonneg (s * x)))]
    refine this.trans ?_
    rw [mul_pow, show s ^ 2 * u * a ^ 2 = u * (s ^ 2 * a ^ 2) by ring]
    gcongr
  linarith

/-- **The exponential moment** of a function of independent coins. -/
theorem coinE_exp_le {u s : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (a : V → ℝ) (A : Finset V) :
    ∀ f : Finset V → ℝ, (∀ z ∈ A, |s| * a z ≤ 1) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      coinE u A (fun B => Real.exp (s * f B)) ≤
        Real.exp (s * coinE u A f + s ^ 2 * u * ∑ z ∈ A, a z ^ 2) := by
  induction A using Finset.induction_on with
  | empty => intro f _ _; simp [coinE, coin]
  | insert z A hz ih =>
    intro f hs hf
    rw [coinE_insert hz, coinE_insert hz]
    set g : Finset V → ℝ := fun B => (1 - u) * f B + u * f (insert z B) with hg
    have hstep : ∀ B ⊆ A, (1 - u) * Real.exp (s * f B) + u * Real.exp (s * f (insert z B)) ≤
        Real.exp (s ^ 2 * u * a z ^ 2) * Real.exp (s * g B) := by
      intro B hB
      have hd := hf z (mem_insert_self _ _) B (hB.trans (subset_insert _ _))
      rw [Finset.erase_eq_of_notMem fun h => hz (hB h)] at hd
      have := two_point_exp_le h0 h1 hd (hs z (mem_insert_self _ _)) (f B)
      rw [← Real.exp_add]
      simp only [add_sub_cancel] at this
      refine this.trans (le_of_eq ?_)
      congr 1; rw [hg]; ring
    refine (coinE_mono h0 h1 hstep).trans ?_
    rw [coinE_const_mul]
    have hih := ih g (fun w hw => hs w (mem_insert_of_mem hw)) ?_
    · refine (mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add, Finset.sum_insert hz]; congr 1; ring
    · intro w hw B hB
      have hwz : w ≠ z := fun h => hz (h ▸ hw)
      have d1 := hf w (mem_insert_of_mem hw) B (hB.trans (subset_insert _ _))
      have d2 := hf w (mem_insert_of_mem hw) (insert z B) (insert_subset_insert _ hB)
      rw [Finset.insert_comm, Finset.erase_insert_of_ne hwz.symm] at d2
      have e : g (insert w B) - g (B.erase w) = (1 - u) * (f (insert w B) - f (B.erase w)) +
          u * (f (insert z (insert w B)) - f (insert z (B.erase w))) := by rw [hg]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]
      nlinarith

/-- Upper deviations, with a free exponential parameter. -/
theorem coin_upper_exp {u s r : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hs0 : 0 ≤ s) {a : V → ℝ} {A : Finset V}
    {f : Finset V → ℝ} (hs : ∀ z ∈ A, s * a z ≤ 1)
    (hf : ∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) :
    coinE u A (fun B => if coinE u A f + r ≤ f B then 1 else 0) ≤
      Real.exp (-(s * r) + s ^ 2 * u * ∑ z ∈ A, a z ^ 2) := by
  have h := coinE_exp_le (s := s) h0 h1 a A f (by rwa [abs_of_nonneg hs0]) hf
  have h2 : coinE u A (fun B => if coinE u A f + r ≤ f B then (1 : ℝ) else 0) ≤
      coinE u A fun B => Real.exp (-(s * (coinE u A f + r))) * Real.exp (s * f B) := by
    refine coinE_mono h0 h1 fun B _ => ?_
    rw [← Real.exp_add]
    split_ifs with hB
    · refine Real.one_le_exp ?_
      nlinarith
    · positivity
  refine h2.trans ?_
  rw [coinE_const_mul]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- **Bernstein's bound** for one-sided deviations. -/
theorem coin_upper {u b r : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hb : 0 < b) (hr : 0 < r) {a : V → ℝ}
    {A : Finset V} {f : Finset V → ℝ} (ha : ∀ z ∈ A, a z ≤ b)
    (hf : ∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) :
    coinE u A (fun B => if coinE u A f + r ≤ f B then 1 else 0) ≤
      Real.exp (-(r ^ 2 / (4 * (u * ∑ z ∈ A, a z ^ 2 + b * r)))) := by
  set Q := u * ∑ z ∈ A, a z ^ 2 with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW : 0 < Q + b * r := by positivity
  have hs0 : 0 ≤ r / (2 * (Q + b * r)) := by positivity
  refine (coin_upper_exp (r := r) h0 h1 hs0 (a := a) (fun z hz => ?_) hf).trans ?_
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [ha z hz]
  · rw [Real.exp_le_exp, mul_assoc _ u, ← hQ]
    have e : (r / (2 * (Q + b * r))) ^ 2 * (Q + b * r) = r ^ 2 / (4 * (Q + b * r)) := by
      field_simp; ring
    have e2 : r / (2 * (Q + b * r)) * r = 2 * (r ^ 2 / (4 * (Q + b * r))) := by field_simp; ring
    have : (r / (2 * (Q + b * r))) ^ 2 * Q ≤ (r / (2 * (Q + b * r))) ^ 2 * (Q + b * r) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    linarith

/-- **Bernstein's bound** for two-sided deviations, equation (7.12) of the hard-core paper. -/
theorem coin_two_sided {u b r : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hb : 0 < b) (hr : 0 < r) {a : V → ℝ}
    {A : Finset V} {f : Finset V → ℝ} (ha : ∀ z ∈ A, a z ≤ b)
    (hf : ∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) :
    coinE u A (fun B => if r ≤ |f B - coinE u A f| then 1 else 0) ≤
      2 * Real.exp (-(r ^ 2 / (4 * (u * ∑ z ∈ A, a z ^ 2 + b * r)))) := by
  have p1 := coin_upper h0 h1 hb hr ha hf
  have p2 := coin_upper (f := fun B => -f B) h0 h1 hb hr ha fun z hz B hB => by
    rw [neg_sub_neg, abs_sub_comm]; exact hf z hz B hB
  rw [two_mul]
  refine le_trans ?_ (add_le_add p1 p2)
  rw [← coinE_add]
  refine coinE_mono h0 h1 fun B _ => ?_
  rw [coinE_neg]
  by_cases h : r ≤ |f B - coinE u A f|
  · rw [ite_eq_left h]
    rcases le_abs.1 h with h | h
    · rw [ite_eq_left (by linarith)]
      split_ifs <;> norm_num
    · rw [ite_eq_left (show -coinE u A f + r ≤ -f B by linarith)]
      split_ifs <;> norm_num
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end CriticalMixing
