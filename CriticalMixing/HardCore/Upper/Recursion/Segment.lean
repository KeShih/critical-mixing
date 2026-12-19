import CriticalMixing.HardCore.Upper.Recursion.Squared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The recursion along a segment of messages

In the coordinates `y = artanh √q` the recursion is `arsinh (√l ∏ sech y_i)`, so its partial derivatives
are `-√(p q_i)` as in (4.2). `exists_segment` records this along the segment between two input arrays.
The derivative computation follows `hasDerivAt_angF_line` in
`critical-counting/lean/CriticalCounting/HardCore/Contraction.lean`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

theorem tanh_arsinh' (z : ℝ) : Real.tanh (Real.arsinh z) = z / √(1 + z ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh]

theorem tanh_nonneg' {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos y).le

theorem tanh_mem (y : ℝ) : Real.tanh y ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩

theorem tanh_mono' {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rwa [← Real.artanh_le_artanh_iff (tanh_mem a) (tanh_mem b), Real.artanh_tanh, Real.artanh_tanh]

theorem one_sub_tanh_sq' (y : ℝ) : 1 - Real.tanh y ^ 2 = ((Real.cosh y)⁻¹) ^ 2 := by
  have hc := (Real.cosh_pos y).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow, Real.sinh_sq]
  field_simp
  ring

/-- The message of the odds `z²` is `arsinh z`. -/
theorem artanh_sqrt_odds {z : ℝ} (hz : 0 ≤ z) :
    Real.artanh √(z ^ 2 / (1 + z ^ 2)) = Real.arsinh z := by
  rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz, ← tanh_arsinh', Real.artanh_tanh]

theorem tanh_artanh_sqrt {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Real.tanh (Real.artanh √q) ^ 2 = q := by
  rw [Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg q], ?_⟩, Real.sq_sqrt hq]
  rw [Real.sqrt_lt' one_pos]; simpa using hq'

section

variable {ι : Type} {l : ℝ} {s : Finset ι}

/-- `√l ∏ sech y_i`, the square root of the odds. -/
def rodds (l : ℝ) (s : Finset ι) (y : ι → ℝ) : ℝ :=
  √l * Real.exp (-∑ i ∈ s, Real.log (Real.cosh (y i)))

theorem rodds_nonneg (l : ℝ) (s : Finset ι) (y : ι → ℝ) : 0 ≤ rodds l s y :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem rodds_sq (hl : 0 ≤ l) (s : Finset ι) (y : ι → ℝ) :
    rodds l s y ^ 2 = l * ∏ i ∈ s, (1 - Real.tanh (y i) ^ 2) := by
  rw [rodds, mul_pow, Real.sq_sqrt hl, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [one_sub_tanh_sq', Real.exp_log (Real.cosh_pos _)]

theorem par_eq_rodds (hl : 0 ≤ l) (s : Finset ι) (y : ι → ℝ) :
    par l s (fun i => Real.tanh (y i) ^ 2) = rodds l s y ^ 2 / (1 + rodds l s y ^ 2) := by
  rw [rodds_sq hl, par]

theorem sqrt_par_eq (hl : 0 ≤ l) (s : Finset ι) (y : ι → ℝ) :
    √(par l s fun i => Real.tanh (y i) ^ 2) = Real.tanh (Real.arsinh (rodds l s y)) := by
  rw [par_eq_rodds hl, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (rodds_nonneg l s y), tanh_arsinh']

theorem msg_par_eq (d : ℕ) (hl : 0 ≤ l) {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i < 1) :
    msg d (par l s q) = √(d : ℝ) * Real.arsinh (rodds l s fun i => Real.artanh √(q i)) := by
  rw [msg, par_congr (q' := fun i => Real.tanh (Real.artanh √(q i)) ^ 2)
    (fun i hi => (tanh_artanh_sqrt (hq i hi).1 (hq i hi).2).symm), par_eq_rodds hl,
    artanh_sqrt_odds (rodds_nonneg _ _ _)]

theorem hasDerivAt_rodds (l : ℝ) (s : Finset ι) (a b : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => rodds l s fun i => a i + t * b i)
      (rodds l s (fun i => a i + t * b i) * -∑ i ∈ s, Real.tanh (a i + t * b i) * b i) t := by
  have hlin : ∀ i, HasDerivAt (fun t => a i + t * b i) (b i) t := fun i => by
    simpa using ((hasDerivAt_id t).mul_const (b i)).const_add (a i)
  have hlog : ∀ i ∈ s, HasDerivAt (fun t => Real.log (Real.cosh (a i + t * b i)))
      (Real.tanh (a i + t * b i) * b i) t := fun i _ =>
    ((hlin i).cosh.log (Real.cosh_pos _).ne').congr_deriv (by
      rw [Real.tanh_eq_sinh_div_cosh]; ring)
  refine ((HasDerivAt.fun_sum hlog).neg.exp.const_mul √l).congr_deriv ?_
  simp only [rodds, Pi.neg_apply]
  ring

theorem hasDerivAt_arsinh_rodds (l : ℝ) (s : Finset ι) (a b : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => Real.arsinh (rodds l s fun i => a i + t * b i))
      (-∑ i ∈ s, Real.tanh (Real.arsinh (rodds l s fun i => a i + t * b i)) *
        Real.tanh (a i + t * b i) * b i) t := by
  refine (hasDerivAt_rodds l s a b t).arsinh.congr_deriv ?_
  simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [tanh_arsinh']
  ring

/-- The recursion along the segment between two arrays of messages. The derivative is (4.2). -/
theorem exists_segment (d : ℕ) (hl : 0 ≤ l) {q q' : ι → ℝ} {m : ℝ} (hm : m < 1)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ m) (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ m) :
    ∃ (r : ℝ → ι → ℝ) (F : ℝ → ℝ), F 0 = msg d (par l s q') ∧ F 1 = msg d (par l s q) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i ∈ s, (0 ≤ r t i ∧ r t i ≤ m) ∧
          msg d (r t i) = msg d (q' i) + t * (msg d (q i) - msg d (q' i))) ∧
        HasDerivAt F (-∑ i ∈ s, √(par l s (r t) * r t i) * (msg d (q i) - msg d (q' i))) t := by
  set a : ι → ℝ := fun i => Real.artanh √(q' i) with ha
  set b : ι → ℝ := fun i => Real.artanh √(q i) - Real.artanh √(q' i) with hb
  have hlt : ∀ x : ℝ, 0 ≤ x → x ≤ m → √x < 1 := fun x _ hx => by
    rw [Real.sqrt_lt' one_pos]; simpa using hx.trans_lt hm
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ a i + t * b i := fun t ht i => by
    have h1 : 0 ≤ Real.artanh √(q i) := Real.artanh_nonneg (Real.sqrt_nonneg _)
    have h2 : 0 ≤ Real.artanh √(q' i) := Real.artanh_nonneg (Real.sqrt_nonneg _)
    have e : a i + t * b i = (1 - t) * Real.artanh √(q' i) + t * Real.artanh √(q i) := by
      simp only [ha, hb]; ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) h2) (mul_nonneg ht.1 h1)
  refine ⟨fun t i => Real.tanh (a i + t * b i) ^ 2,
    fun t => √(d : ℝ) * Real.arsinh (rodds l s fun i => a i + t * b i), ?_, ?_, ?_⟩
  · rw [msg_par_eq d hl fun i hi => ⟨(hq' i hi).1, (hq' i hi).2.trans_lt hm⟩]
    simp [ha]
  · rw [msg_par_eq d hl fun i hi => ⟨(hq i hi).1, (hq i hi).2.trans_lt hm⟩]
    simp [ha, hb]
  · intro t ht
    refine ⟨fun i hi => ⟨⟨sq_nonneg _, ?_⟩, ?_⟩, ?_⟩
    · have hm0 : 0 ≤ m := (hq i hi).1.trans (hq i hi).2
      have hms : √m ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [Real.sqrt_nonneg m], hlt m hm0 le_rfl⟩
      have hle : ∀ x, 0 ≤ x → x ≤ m → Real.artanh √x ≤ Real.artanh √m := fun x _ hx =>
        Real.artanh_le_artanh (by linarith [Real.sqrt_nonneg x]) hms.2 (Real.sqrt_le_sqrt hx)
      have h1 := hle _ (hq i hi).1 (hq i hi).2
      have h2 := hle _ (hq' i hi).1 (hq' i hi).2
      have h3 : a i + t * b i ≤ Real.artanh √m := by
        simp only [ha, hb]
        nlinarith [ht.1, ht.2]
      have h4 := tanh_mono' h3
      rw [Real.tanh_artanh hms] at h4
      calc _ ≤ √m ^ 2 := pow_le_pow_left₀ (tanh_nonneg' (hnn t ht i)) h4 2
        _ = m := Real.sq_sqrt hm0
    · simp only [msg]
      rw [Real.sqrt_sq (tanh_nonneg' (hnn t ht i)), Real.artanh_tanh]
      simp only [ha, hb]
      ring
    · refine ((hasDerivAt_arsinh_rodds l s a b t).const_mul √(d : ℝ)).congr_deriv ?_
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (tanh_nonneg' (hnn t ht i)),
        sqrt_par_eq hl]
      simp only [msg, hb]
      ring

end

/-- A comparison of increments on the unit interval. -/
theorem abs_sub_le_of_deriv {F F' g g' : ℝ → ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F' t| ≤ g' t) : |F 1 - F 0| ≤ g 1 - g 0 := by
  have key : ∀ k k' : ℝ → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt k (k' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k' t) → k 0 ≤ k 1 := fun k k' hk hk' => by
    have hs : interior (Set.Icc (0 : ℝ) 1) ⊆ Set.Icc 0 1 := interior_subset
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hk t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hk t (hs ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hk t (hs ht)).deriv]; exact hk' t (hs ht))
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h1 := key (fun t => g t - F t) (fun t => g' t - F' t) (fun t ht => (hg t ht).sub (hF t ht))
    fun t ht => by linarith [(abs_le.1 (h t ht)).2]
  have h2 := key (fun t => g t + F t) (fun t => g' t + F' t) (fun t ht => (hg t ht).add (hF t ht))
    fun t ht => by linarith [(abs_le.1 (h t ht)).1]
  rw [abs_le]
  constructor <;> linarith

end CriticalMixing.HardCoreUpper.Recursion
