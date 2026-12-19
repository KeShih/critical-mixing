import CriticalMixing.Shared.CompareTilt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cubic response

Proof of `CubicResponse`. Write `z_i` for the change of the mean at `i` and `A = 3 K / 4`. A tilt of the
sites with `|z_i| > v w_i` by fields of size `(v / A) ^ 3` in the directions of `z_i` gives
`∑ (|z_i| - v w_i)_+ ≤ A ^ 3 D / v ^ 3` (`sum_excess_le`). The weighted sum of squares of the excesses has
derivative `-2` times this sum in `v`, so it is at most `A ^ 3 D / v ^ 2` (`sum_excess_sq_le`).
-/

noncomputable section

open Finset

namespace CriticalMixing.Shared

section Calculus

/-- The square of the positive part is differentiable. -/
theorem hasDerivAt_posPart_sq (x : ℝ) : HasDerivAt (fun y => max y 0 ^ 2) (2 * max x 0) x := by
  rw [hasDerivAt_iff_isLittleO]
  have h : (fun y => max y 0 ^ 2 - max x 0 ^ 2 - (y - x) • (2 * max x 0)) =O[nhds x]
      fun y => (y - x) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul,
      abs_le]
    rcases le_total y 0 with hy | hy <;> rcases le_total x 0 with hx | hx
    · simp only [max_eq_right hx, max_eq_right hy]
      constructor <;> nlinarith [sq_nonneg (y - x)]
    · simp only [max_eq_left hx, max_eq_right hy]
      constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hy) hx, sq_nonneg x, sq_nonneg y]
    · simp only [max_eq_right hx, max_eq_left hy]
      constructor <;> nlinarith [mul_nonneg hy (neg_nonneg.2 hx), sq_nonneg x, sq_nonneg y]
    · simp only [max_eq_left hx, max_eq_left hy]
      constructor <;> nlinarith [sq_nonneg (y - x)]
  refine h.trans_isLittleO ?_
  simp_rw [pow_two]
  have h1 : (fun y : ℝ => y - x) =o[nhds x] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    have : Filter.Tendsto (fun y : ℝ => y - x) (nhds x) (nhds (x - x)) :=
      (continuous_id.sub continuous_const).tendsto x
    rwa [sub_self] at this
  simpa using h1.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y - x) (nhds x))

/-- Optimization over `x` in `X ≤ W x + c / x`. -/
theorem le_two_sqrt_of_forall {X W c : ℝ} (hW : 0 < W) (hc : 0 ≤ c)
    (h : ∀ x, 0 < x → X ≤ W * x + c / x) : X ≤ 2 * √(W * c) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (by positivity)
  have h1 := h (X / (2 * W)) (by positivity)
  have h2 : W * (X / (2 * W)) + c / (X / (2 * W)) = X / 2 + 2 * W * c / X := by field_simp
  rw [h2] at h1
  have h3 : X / 2 ≤ 2 * W * c / X := by linarith
  rw [le_div_iff₀ hX] at h3
  have h4 : (X / 2) ^ 2 ≤ W * c := by nlinarith
  have := Real.le_sqrt_of_sq_le h4
  linarith

/-- The function `t ^ (1/3)` integrates to `3/4`. -/
theorem le_of_deriv_le_cbrt {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (h : ∀ t, 0 ≤ t → t ≤ 1 → f' t ≤ C * t ^ (1 / 3 : ℝ)) : f 1 ≤ 3 / 4 * C := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => 3 / 4 * C * t ^ (4 / 3 : ℝ) - f t)
      (C * t ^ (1 / 3 : ℝ) - f' t) t := fun t => by
    refine (((Real.hasDerivAt_rpow_const (x := t) (p := 4 / 3) (Or.inr (by norm_num))).const_mul
      (3 / 4 * C)).sub (hf t)).congr_deriv ?_
    rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]
    ring
  have hm : MonotoneOn (fun t : ℝ => 3 / 4 * C * t ^ (4 / 3 : ℝ) - f t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t).deriv]
    linarith [h t ht'.1 ht'.2]
  have := hm (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [h0, Real.one_rpow] at this
  rw [Real.zero_rpow (by norm_num)] at this
  linarith

end Calculus

variable {V : Type} [Fintype V] [DecidableEq V] {π ξ : (V → Bool) → ℝ} {I : Finset V} {w : V → ℝ}
  {K : ℝ}

/-- The response hypothesis of `CubicResponse`. -/
def Response (π : (V → Bool) → ℝ) (I : Finset V) (w : V → ℝ) (K : ℝ) : Prop :=
  ∀ (h : V → ℝ) (b : ℝ), 0 ≤ b → b ≤ 1 → (∀ i, |h i| ≤ b) → (∀ i, i ∉ I → h i = 0) →
    ∀ i ∈ I, |marg (tilt π h) i - marg π i| ≤ K * w i * b ^ (1 / 3 : ℝ)

/-- One tilt of size `b` on `S` bounds a linear function of the mean changes. -/
theorem sum_mul_marg_sub_le (hπ : IsLaw π) (hξ : IsLaw ξ) (hac : ∀ σ, π σ = 0 → ξ σ = 0)
    (hresp : Response π I w K) {S : Finset V} (hS : S ⊆ I) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {h : V → ℝ} (hS0 : ∀ i, i ∉ S → h i = 0) (hb : ∀ i, |h i| ≤ a ^ 3) :
    ∑ i ∈ S, h i * (marg ξ i - marg π i) ≤
      kl ξ π + 3 / 4 * (K * a ^ 4 * ∑ i ∈ S, w i) := by
  have hsum : ∀ g : V → ℝ, ∑ i, h i * g i = ∑ i ∈ S, h i * g i := fun g =>
    (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hS0 i hi, zero_mul]).symm
  have hz : lin (fun i => 0 + 0 * h i) = fun _ : V → Bool => (0 : ℝ) := by
    funext σ
    simp [lin]
  have hone : (fun i => 0 + 1 * h i) = h := by
    funext i
    ring
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.log (expZ π (lin fun i => 0 + t * h i)) -
      t * ∑ i ∈ S, h i * marg π i)
      (∑ i ∈ S, h i * (marg (tilt π fun i => 0 + t * h i) i - marg π i)) t := fun t => by
    refine ((hasDerivAt_log_expZ_line hπ (fun _ => 0) h t).sub
      ((hasDerivAt_id t).mul_const (∑ i ∈ S, h i * marg π i))).congr_deriv ?_
    rw [hsum, one_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := le_of_deriv_le_cbrt (C := K * a ^ 4 * ∑ i ∈ S, w i) hd
    (by rw [hz, expZ_zero hπ]; simp) (fun t ht0 ht1 => by
      have ht3 : (t * a ^ 3) ^ (1 / 3 : ℝ) = t ^ (1 / 3 : ℝ) * a := by
        rw [Real.mul_rpow ht0 (by positivity)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
        norm_num
      have hr := hresp (fun i => 0 + t * h i) (t * a ^ 3) (by positivity)
        ((mul_le_of_le_one_left (pow_nonneg ha0 3) ht1).trans (pow_le_one₀ ha0 ha1))
        (fun i => by
          rw [zero_add, abs_mul, abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_left (hb i) ht0)
        (fun i hi => by rw [hS0 i fun hi' => hi (hS hi')]; ring)
      rw [ht3] at hr
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul (hb i) (hr i (hS hi)) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring)
  rw [hone] at h1
  have h2 := mean_sub_log_le_kl hξ hπ hac (lin h)
  rw [mean_lin, hsum] at h2
  have h3 : ∑ i ∈ S, h i * (marg ξ i - marg π i) =
      ∑ i ∈ S, h i * marg ξ i - ∑ i ∈ S, h i * marg π i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  linarith

/-- The excesses `(|z_i| - v w_i)_+` sum to at most `A ^ 3 D / v ^ 3`, where `A = 3 K / 4`. -/
theorem sum_excess_le (hπ : IsLaw π) (hξ : IsLaw ξ) (hac : ∀ σ, π σ = 0 → ξ σ = 0)
    (hresp : Response π I w K) (hK : 0 < K) {v : ℝ} (hv : 0 < v) (hvK : v ≤ 3 * K / 4) :
    ∑ i ∈ I, max (|marg ξ i - marg π i| - v * w i) 0 ≤ (3 * K / 4) ^ 3 * kl ξ π / v ^ 3 := by
  set A := 3 * K / 4 with hA
  have hA0 : 0 < A := by positivity
  have ha0 : 0 ≤ v / A := by positivity
  have ha1 : v / A ≤ 1 := (div_le_one hA0).2 hvK
  set S := I.filter fun i => v * w i < |marg ξ i - marg π i| with hSdef
  let h : V → ℝ := fun i => if i ∈ S then (v / A) ^ 3 * SignType.sign (marg ξ i - marg π i) else 0
  have hb : ∀ i, |h i| ≤ (v / A) ^ 3 := fun i => by
    have hp : 0 ≤ (v / A) ^ 3 := by positivity
    simp only [h]
    split_ifs
    · rw [abs_mul, abs_of_nonneg hp]
      refine mul_le_of_le_one_right hp ?_
      rcases lt_trichotomy (marg ξ i - marg π i) 0 with h0 | h0 | h0
      · simp [sign_neg h0]
      · simp [h0]
      · simp [sign_pos h0]
    · simpa using hp
  have h1 := sum_mul_marg_sub_le hπ hξ hac hresp (Finset.filter_subset _ I) ha0 ha1
    (h := h) (fun i hi => ite_eq_right hi) hb
  have h2 : ∑ i ∈ S, h i * (marg ξ i - marg π i) =
      (v / A) ^ 3 * ∑ i ∈ S, |marg ξ i - marg π i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [h]
    rw [ite_eq_left hi, mul_assoc, sign_mul_self]
  have h3 : ∑ i ∈ I, max (|marg ξ i - marg π i| - v * w i) 0 =
      ∑ i ∈ S, |marg ξ i - marg π i| - v * ∑ i ∈ S, w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hSdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h0
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have h4 : 3 / 4 * (K * (v / A) ^ 4 * ∑ i ∈ S, w i) = (v / A) ^ 3 * (v * ∑ i ∈ S, w i) := by
    have : K = 4 / 3 * A := by rw [hA]; ring
    rw [this]
    field_simp
  rw [h2, h4] at h1
  rw [h3, le_div_iff₀ (by positivity)]
  have h5 : (v / A) ^ 3 * (∑ i ∈ S, |marg ξ i - marg π i| - v * ∑ i ∈ S, w i) ≤ kl ξ π := by
    linarith
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
  linarith

/-- The weighted squares of the excesses sum to at most `A ^ 3 D / v ^ 2`, where `A = 3 K / 4`. -/
theorem sum_excess_sq_le (hπ : IsLaw π) (hξ : IsLaw ξ) (hac : ∀ σ, π σ = 0 → ξ σ = 0)
    (hresp : Response π I w K) (hK : 0 < K) (hw : ∀ i ∈ I, 0 < w i)
    (hz : ∀ i ∈ I, |marg ξ i - marg π i| ≤ 3 * K / 4 * w i) {v : ℝ} (hv : 0 < v) :
    ∑ i ∈ I, max (|marg ξ i - marg π i| - v * w i) 0 ^ 2 / w i ≤
      (3 * K / 4) ^ 3 * kl ξ π / v ^ 2 := by
  have hD := kl_nonneg_of_ac hξ hπ hac
  have hA0 : 0 < 3 * K / 4 := by positivity
  have hlarge : ∀ y, 3 * K / 4 ≤ y →
      ∑ i ∈ I, max (|marg ξ i - marg π i| - y * w i) 0 ^ 2 / w i = 0 := fun y hy =>
    Finset.sum_eq_zero fun i hi => by
      have h1 := mul_le_mul_of_nonneg_right hy (hw i hi).le
      rw [max_eq_right (by linarith [hz i hi])]
      simp
  rcases le_or_gt (3 * K / 4) v with hvK | hvK
  · rw [hlarge v hvK]
    positivity
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt
      (fun y : ℝ => ∑ i ∈ I, max (|marg ξ i - marg π i| - y * w i) 0 ^ 2 / w i -
        (3 * K / 4) ^ 3 * kl ξ π / y ^ 2)
      (2 * ((3 * K / 4) ^ 3 * kl ξ π / y ^ 3 -
        ∑ i ∈ I, max (|marg ξ i - marg π i| - y * w i) 0)) y := fun y hy => by
    have h1 : ∀ i ∈ I, HasDerivAt
        (fun y : ℝ => max (|marg ξ i - marg π i| - y * w i) 0 ^ 2 / w i)
        (-2 * max (|marg ξ i - marg π i| - y * w i) 0) y := fun i hi => by
      have h2 : HasDerivAt (fun y : ℝ => |marg ξ i - marg π i| - y * w i) (-w i) y :=
        (((hasDerivAt_id y).mul_const (w i)).const_sub _).congr_deriv (by ring)
      refine (((hasDerivAt_posPart_sq _).comp y h2).div_const (w i)).congr_deriv ?_
      have := (hw i hi).ne'
      field_simp
    have h3 : HasDerivAt (fun y : ℝ => (3 * K / 4) ^ 3 * kl ξ π / y ^ 2)
        (-2 * ((3 * K / 4) ^ 3 * kl ξ π / y ^ 3)) y := by
      refine ((hasDerivAt_const y ((3 * K / 4) ^ 3 * kl ξ π)).div (hasDerivAt_pow 2 y)
        (by positivity)).congr_deriv ?_
      field_simp
      ring
    refine ((HasDerivAt.fun_sum h1).sub h3).congr_deriv ?_
    rw [← Finset.mul_sum]
    ring
  have hm : MonotoneOn
      (fun y : ℝ => ∑ i ∈ I, max (|marg ξ i - marg π i| - y * w i) 0 ^ 2 / w i -
        (3 * K / 4) ^ 3 * kl ξ π / y ^ 2) (Set.Icc v (3 * K / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y (hv.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hv.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    have hy' := interior_subset hy
    have hy0 := hv.trans_le hy'.1
    rw [(hd y hy0).deriv]
    linarith [sum_excess_le hπ hξ hac hresp hK hy0 hy'.2]
  have h1 := hm (Set.left_mem_Icc.2 hvK.le) (Set.right_mem_Icc.2 hvK.le) hvK.le
  simp only [hlarge _ le_rfl] at h1
  have h2 : 0 ≤ (3 * K / 4) ^ 3 * kl ξ π / (3 * K / 4) ^ 2 := by positivity
  linarith

/-- Cubic response. -/
theorem cubicResponse : CubicResponse := by
  intro V _ _ π ξ hπ hξ hac I w K hK hw hz hresp
  have hD := kl_nonneg_of_ac hξ hπ hac
  have hA0 : 0 < 3 * K / 4 := by positivity
  have hsq : ∀ v, 0 < v → ∑ i ∈ I, max (|marg ξ i - marg π i| - v * w i) 0 ^ 2 / w i ≤
      (3 * K / 4) ^ 3 * kl ξ π / v ^ 2 := fun v hv =>
    sum_excess_sq_le hπ hξ hac hresp hK hw hz hv
  have hone : ∀ v, 0 < v → ∑ i ∈ I, max (|marg ξ i - marg π i| - v * w i) 0 ≤
      (3 * K / 4) ^ 3 * kl ξ π / v ^ 3 := fun v hv => by
    rcases le_or_gt v (3 * K / 4) with hvK | hvK
    · exact sum_excess_le hπ hξ hac hresp hK hv hvK
    · rw [Finset.sum_eq_zero fun i hi => max_eq_right (by
        linarith [hz i hi, mul_le_mul_of_nonneg_right hvK.le (hw i hi).le])]
      positivity
  constructor
  · rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    have hW : 0 < ∑ i ∈ I, w i := Finset.sum_pos hw hI
    have h := le_two_sqrt_of_forall (X := ∑ i ∈ I, (marg ξ i - marg π i) ^ 2 / w i)
      (c := 3 * (3 * K / 4) ^ 3 * kl ξ π) hW (by positivity) fun x hx => by
        have hv := Real.sqrt_pos.2 hx
        have hx2 := Real.sq_sqrt hx.le
        generalize √x = v at hv hx2
        subst hx2
        have hi : ∀ i ∈ I, (marg ξ i - marg π i) ^ 2 / w i ≤ w i * v ^ 2 +
            2 * v * max (|marg ξ i - marg π i| - v * w i) 0 +
              max (|marg ξ i - marg π i| - v * w i) 0 ^ 2 / w i := fun i hi => by
          have hwi := hw i hi
          rw [← sq_abs (marg ξ i - marg π i)]
          have h0 := abs_nonneg (marg ξ i - marg π i)
          generalize |marg ξ i - marg π i| = z at h0
          have e : w i * v ^ 2 + 2 * v * max (z - v * w i) 0 + max (z - v * w i) 0 ^ 2 / w i =
              (v * w i + max (z - v * w i) 0) ^ 2 / w i := by
            field_simp
            ring
          rw [e]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ?_ 2) hwi.le
          linarith [le_max_left (z - v * w i) 0]
        refine (Finset.sum_le_sum hi).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left (hone v hv) (by positivity : 0 ≤ 2 * v)
        have e1 : 2 * v * ((3 * K / 4) ^ 3 * kl ξ π / v ^ 3) =
            2 * ((3 * K / 4) ^ 3 * kl ξ π / v ^ 2) := by field_simp
        have e2 : 3 * (3 * K / 4) ^ 3 * kl ξ π / v ^ 2 =
            3 * ((3 * K / 4) ^ 3 * kl ξ π / v ^ 2) := by ring
        rw [e1] at h1
        rw [e2]
        linarith [hsq v hv]
    refine h.trans (le_of_eq ?_)
    congr 2
    ring
  · intro ε hε
    have h1 := hsq (ε / 2) (by positivity)
    have e : 16 * (3 * K / 4) ^ 3 * kl ξ π / ε ^ 2 =
        4 * ((3 * K / 4) ^ 3 * kl ξ π / (ε / 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num))
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi => ?_
    have hwi := hw i hi
    split_ifs with h0
    · rw [← sq_abs (marg ξ i - marg π i), mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hwi.le
      have h2 := le_max_left (|marg ξ i - marg π i| - ε / 2 * w i) 0
      have h3 : |marg ξ i - marg π i| ≤ 2 * max (|marg ξ i - marg π i| - ε / 2 * w i) 0 := by
        linarith
      refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (le_of_eq ?_)
      ring
    · positivity

end CriticalMixing.Shared
