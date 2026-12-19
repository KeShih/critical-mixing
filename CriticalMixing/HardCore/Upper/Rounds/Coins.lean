import CriticalMixing.HardCore.Upper.Interfaces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Independent coins on a finite set

`avg u A f` is the mean of `f B` when `B` is a random subset of `A` of density `u`.
`coinDeviation` is the deviation bound (7.12), with the constant `1 / 4`. The exponential moment is
bounded by induction on the number of coins, which replaces the martingale of the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean of `f` over a random subset of `A` of density `u`. -/
def avg (u : ℝ) (A : Finset V) (f : Finset V → ℝ) : ℝ := ∑ B ∈ A.powerset, bern u A B * f B

theorem bern_insert_left {z : V} {A B : Finset V} (hz : z ∉ A) (hB : B ⊆ A) (u : ℝ) :
    bern u (insert z A) B = (1 - u) * bern u A B := by
  rw [bern, Finset.prod_insert hz, ite_eq_right fun h => hz (hB h)]
  rfl

theorem bern_insert_both {z : V} {A B : Finset V} (hz : z ∉ A) (u : ℝ) :
    bern u (insert z A) (insert z B) = u * bern u A B := by
  rw [bern, Finset.prod_insert hz, ite_eq_left (Finset.mem_insert_self z B)]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have : v ≠ z := fun h => hz (h ▸ hv)
  simp [this]

theorem avg_empty (u : ℝ) (f : Finset V → ℝ) : avg u ∅ f = f ∅ := by simp [avg, bern]

theorem avg_insert {z : V} {A : Finset V} (hz : z ∉ A) (u : ℝ) (f : Finset V → ℝ) :
    avg u (insert z A) f = avg u A fun B => u * f (insert z B) + (1 - u) * f B := by
  rw [avg, Finset.sum_powerset_insert hz, avg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [bern_insert_left hz (Finset.mem_powerset.1 hB), bern_insert_both hz]
  ring

theorem bern_nn {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : Finset V) : 0 ≤ bern q A B :=
  Finset.prod_nonneg fun v _ => by split_ifs <;> linarith

theorem avg_mono {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {A : Finset V} {f g : Finset V → ℝ}
    (h : ∀ B ⊆ A, f B ≤ g B) : avg u A f ≤ avg u A g :=
  Finset.sum_le_sum fun B hB =>
    mul_le_mul_of_nonneg_left (h B (Finset.mem_powerset.1 hB)) (bern_nn h0 h1 A B)

theorem avg_congr {u : ℝ} {A : Finset V} {f g : Finset V → ℝ} (h : ∀ B ⊆ A, f B = g B) :
    avg u A f = avg u A g :=
  Finset.sum_congr rfl fun B hB => by rw [h B (Finset.mem_powerset.1 hB)]

theorem avg_mul (u c : ℝ) (A : Finset V) (f : Finset V → ℝ) :
    avg u A (fun B => c * f B) = c * avg u A f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_add (u : ℝ) (A : Finset V) (f g : Finset V → ℝ) :
    avg u A (fun B => f B + g B) = avg u A f + avg u A g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sum {ι : Type*} (u : ℝ) (A : Finset V) (s : Finset ι) (f : ι → Finset V → ℝ) :
    avg u A (fun B => ∑ i ∈ s, f i B) = ∑ i ∈ s, avg u A (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_const (u c : ℝ) (A : Finset V) : avg u A (fun _ => c) = c := by
  induction A using Finset.induction_on with
  | empty => rw [avg_empty]
  | insert z A hz ih =>
    rw [avg_insert hz]
    have : (fun _ : Finset V => u * c + (1 - u) * c) = fun _ => c := by funext; ring
    rw [this, ih]

theorem avg_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) {A : Finset V} {f : Finset V → ℝ}
    (h : ∀ B ⊆ A, 0 ≤ f B) : 0 ≤ avg u A f :=
  Finset.sum_nonneg fun B hB => mul_nonneg (bern_nn h0 h1 A B) (h B (Finset.mem_powerset.1 hB))

/-- The mean of a linear function of the random subset. -/
theorem avg_linear (u : ℝ) (A : Finset V) (f : V → ℝ) :
    avg u A (fun B => ∑ z ∈ B, f z) = u * ∑ z ∈ A, f z := by
  induction A using Finset.induction_on with
  | empty => simp [avg_empty]
  | insert z A hz ih =>
    rw [avg_insert hz]
    have : avg u A (fun B => u * ∑ w ∈ insert z B, f w + (1 - u) * ∑ w ∈ B, f w) =
        avg u A (fun B => ∑ w ∈ B, f w + u * f z) := by
      refine avg_congr fun B hB => ?_
      rw [Finset.sum_insert fun h => hz (hB h)]
      ring
    rw [this, avg_add, avg_const, ih, Finset.sum_insert hz]
    ring

theorem exp_le_quad {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
  linarith

/-- One centred coin. -/
theorem coin_exp {u x b : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (hx : |x| ≤ b) (hb : b ≤ 1) :
    u * Real.exp ((1 - u) * x) + (1 - u) * Real.exp (-u * x) ≤ Real.exp (u * b ^ 2) := by
  have hx1 := hx.trans hb
  have e1 : |(1 - u) * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    nlinarith [abs_nonneg x]
  have e2 : |-u * x| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg h0]
    nlinarith [abs_nonneg x]
  have k1 := mul_le_mul_of_nonneg_left (exp_le_quad e1) h0
  have k2 := mul_le_mul_of_nonneg_left (exp_le_quad e2) (by linarith : 0 ≤ 1 - u)
  have hsq : x ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have k3 := Real.add_one_le_exp (u * b ^ 2)
  have k4 : u * (1 + (1 - u) * x + ((1 - u) * x) ^ 2) +
      (1 - u) * (1 + -u * x + (-u * x) ^ 2) = 1 + u * (1 - u) * x ^ 2 := by ring
  have k5 : u * (1 - u) * x ^ 2 ≤ u * b ^ 2 := by
    have : u * (1 - u) ≤ u := by nlinarith
    calc u * (1 - u) * x ^ 2 ≤ u * x ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg x)
      _ ≤ u * b ^ 2 := mul_le_mul_of_nonneg_left hsq h0
  linarith

/-- The centred exponential moment of a function with bounded changes. -/
theorem avg_exp_le {u h : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (A : Finset V) :
    ∀ (a : V → ℝ) (f : Finset V → ℝ), (∀ z ∈ A, |h| * a z ≤ 1) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      avg u A (fun B => Real.exp (h * f B)) ≤
        Real.exp (h * avg u A f + h ^ 2 * (u * ∑ z ∈ A, a z ^ 2)) := by
  induction A using Finset.induction_on with
  | empty => intro a f _ _; simp [avg_empty]
  | insert z A hz ih =>
    intro a f ha hf
    set F : Finset V → ℝ := fun B => u * f (insert z B) + (1 - u) * f B with hF
    have hstep : ∀ B ⊆ A, u * Real.exp (h * f (insert z B)) + (1 - u) * Real.exp (h * f B) ≤
        Real.exp (h ^ 2 * (u * a z ^ 2)) * Real.exp (h * F B) := by
      intro B hB
      have hzB : z ∉ B := fun h => hz (hB h)
      have hd := hf z (Finset.mem_insert_self z A) B (hB.trans (Finset.subset_insert z A))
      rw [Finset.erase_eq_of_notMem hzB] at hd
      have hx : |h * (f (insert z B) - f B)| ≤ |h| * a z := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg h)
      have hc := coin_exp h0 h1 hx (ha z (Finset.mem_insert_self z A))
      rw [mul_pow, sq_abs] at hc
      have e1 : h * f (insert z B) = (1 - u) * (h * (f (insert z B) - f B)) + h * F B := by
        rw [hF]; ring
      have e2 : h * f B = -u * (h * (f (insert z B) - f B)) + h * F B := by rw [hF]; ring
      have hm := mul_le_mul_of_nonneg_right hc (Real.exp_pos (h * F B)).le
      rw [show u * (h ^ 2 * a z ^ 2) = h ^ 2 * (u * a z ^ 2) by ring] at hm
      rw [e1, e2, Real.exp_add, Real.exp_add]
      refine le_trans (le_of_eq ?_) hm
      ring
    have hFd : ∀ w ∈ A, ∀ B ⊆ A, |F (insert w B) - F (B.erase w)| ≤ a w := by
      intro w hw B hB
      have hwz : w ≠ z := fun h => hz (h ▸ hw)
      have d1 := hf w (Finset.mem_insert_of_mem hw) (insert z B) (Finset.insert_subset_insert z hB)
      have d2 := hf w (Finset.mem_insert_of_mem hw) B (hB.trans (Finset.subset_insert z A))
      rw [Finset.insert_comm, Finset.erase_insert_of_ne hwz.symm] at d1
      have e : F (insert w B) - F (B.erase w) =
          u * (f (insert z (insert w B)) - f (insert z (B.erase w))) +
            (1 - u) * (f (insert w B) - f (B.erase w)) := by rw [hF]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
      nlinarith
    rw [avg_insert hz, avg_insert hz, Finset.sum_insert hz]
    refine (avg_mono h0 h1 hstep).trans ?_
    rw [avg_mul]
    refine (mul_le_mul_of_nonneg_left (ih a F (fun w hw => ha w (Finset.mem_insert_of_mem hw)) hFd)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1; ring

/-- The one-sided bound, for a deviation in the direction `σ = ±1`. -/
theorem avg_tail {u b s σ : ℝ} (hσ : |σ| = 1) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hs : 0 < s) (hb : 0 < b)
    (A : Finset V) (a : V → ℝ) (f : Finset V → ℝ) (ha : ∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b)
    (hf : ∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) :
    avg u A (fun B => if s ≤ σ * (f B - avg u A f) then 1 else 0) ≤
      Real.exp (-(1 / 4 * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s))) := by
  set v := u * ∑ z ∈ A, a z ^ 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg h0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : 0 < v + b * s := by positivity
  set k := s / (2 * (v + b * s)) with hk
  have hk0 : 0 < k := by positivity
  have hkb : k * b ≤ 1 := by
    rw [hk, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hmom := avg_exp_le (h := σ * k) h0 h1 A a f (fun z hz => by
    rw [abs_mul, hσ, one_mul, abs_of_pos hk0]
    exact (mul_le_mul_of_nonneg_left (ha z hz).2 hk0.le).trans hkb) hf
  have hpt : ∀ B ⊆ A, (if s ≤ σ * (f B - avg u A f) then (1 : ℝ) else 0) ≤
      Real.exp (-(σ * k) * avg u A f - k * s) * Real.exp (σ * k * f B) := by
    intro B _
    split_ifs with h
    · rw [← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h hk0.le
      linarith
    · positivity
  refine (avg_mono h0 h1 hpt).trans ?_
  rw [avg_mul]
  refine (mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have e : -(σ * k) * avg u A f - k * s + (σ * k * avg u A f + (σ * k) ^ 2 * v) =
      -(k * s) + k ^ 2 * v := by rw [mul_pow, hσ2]; ring
  rw [← hv, e]
  have e1 : k * (v + b * s) = s / 2 := by rw [hk]; field_simp
  have e2 : 1 / 4 * s ^ 2 / (v + b * s) = k * s / 2 := by rw [hk]; field_simp; ring
  rw [e2]
  have e3 : k ^ 2 * v ≤ k * (k * (v + b * s)) := by
    have : k ^ 2 * v ≤ k ^ 2 * (v + b * s) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg k)
    linarith
  rw [e1] at e3
  linarith

/-- **The deviation bound (7.12).** -/
theorem coinDeviation : CoinDeviation := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro V _ _ A u b s a f h0 h1 hs hb ha hf
  have t1 := avg_tail (σ := 1) (by simp) h0 h1 hs hb A a f ha hf
  have t2 := avg_tail (σ := -1) (by simp) h0 h1 hs hb A a f ha hf
  rw [two_mul]
  refine le_trans ?_ (add_le_add t1 t2)
  rw [← avg_add]
  refine avg_mono h0 h1 fun B _ => ?_
  change (if s ≤ |f B - avg u A f| then (1 : ℝ) else 0) ≤ _
  by_cases h : s ≤ |f B - avg u A f|
  · rw [ite_eq_left h]
    rcases le_abs.1 h with h' | h'
    · rw [ite_eq_left (by linarith : s ≤ 1 * (f B - avg u A f))]
      split_ifs <;> norm_num
    · rw [ite_eq_left (by linarith : s ≤ -1 * (f B - avg u A f))]
      split_ifs <;> norm_num
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end CriticalMixing.HardCoreUpper.Rounds
