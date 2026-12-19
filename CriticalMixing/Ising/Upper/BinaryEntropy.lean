import CriticalMixing.Core.Interfaces
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Relative entropy of two spins

`klB y m` is the divergence between the spin laws of means `y` and `m`. The two bounds are (2.4).
-/

noncomputable section

namespace CriticalMixing.IsingUpper

/-- The relative entropy `D(B(y) ‖ B(m))` of the spin laws with means `y` and `m`. -/
def klB (y m : ℝ) : ℝ :=
  (1 + y) / 2 * Real.log ((1 + y) / (1 + m)) + (1 - y) / 2 * Real.log ((1 - y) / (1 - m))

/-- The first bound in (2.4). -/
theorem klB_le {y m : ℝ} (hy : |y| ≤ 1) (hm : |m| < 1) : klB y m ≤ (y - m) ^ 2 / (1 - m ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  obtain ⟨h3, h4⟩ := abs_lt.1 hm
  have key : ∀ u v : ℝ, 0 ≤ u → 0 < v → u * Real.log (u / v) ≤ u * (u / v - 1) := by
    intro u v hu hv
    rcases hu.eq_or_lt with rfl | hu
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hv)) hu.le
  have e1 := key (1 + y) (1 + m) (by linarith) (by linarith)
  have e2 := key (1 - y) (1 - m) (by linarith) (by linarith)
  have hp : 0 < 1 + m := by linarith
  have hq : 0 < 1 - m := by linarith
  have e3 : (y - m) ^ 2 / (1 - m ^ 2) =
      ((1 + y) * ((1 + y) / (1 + m) - 1) + (1 - y) * ((1 - y) / (1 - m) - 1)) / 2 := by
    rw [show 1 - m ^ 2 = (1 + m) * (1 - m) by ring]
    field_simp; ring
  rw [e3]; unfold klB; linarith

/-- `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3` on the whole domain. -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hd : ∀ x, -1 < x → HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx' : (1 + x) ≠ 0 := by linarith
    have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id x).const_add 1).log hx')
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hg0 : g 0 = 0 := by simp [g]
  suffices 0 ≤ g x by simp only [g] at this; linarith
  rcases le_total 0 x with h0 | h0
  · have hm : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y hy => (hd y (by linarith [Set.mem_Ici.1 hy])).continuousAt.continuousWithinAt)
        (fun y hy => ?_) fun y hy => ?_
      · rw [interior_Ici] at hy
        exact (hd y (by linarith [Set.mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hy
        have hy' := Set.mem_Ioi.1 hy
        rw [(hd y (by linarith)).deriv]; positivity
    simpa [hg0] using hm Set.self_mem_Ici (Set.mem_Ici.2 h0) h0
  · have hm : AntitoneOn g (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
        (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt)
        (fun y hy => ?_) fun y hy => ?_
      · rw [interior_Ioc] at hy
        exact (hd y hy.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hy
        rw [(hd y hy.1).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [mul_nonneg (neg_nonneg.2 hy.2.le) (sq_nonneg y)]) (by linarith [hy.1])
    simpa [hg0] using hm (Set.mem_Ioc.2 ⟨hx, h0⟩) (Set.mem_Ioc.2 ⟨by norm_num, le_rfl⟩) h0

/-- The second bound in (2.4), when the reference variance is at least `1 / 8`. -/
theorem klB_le_cubic {y m : ℝ} (hy : |y| ≤ 1) (hm : |m| < 1) (hv : 1 / 8 ≤ 1 - m ^ 2) :
    klB y m ≤ (y - m) ^ 2 / (2 * (1 - m ^ 2)) + 4096 * |y - m| ^ 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  obtain ⟨h3, h4⟩ := abs_lt.1 hm
  have hp : 1 / 16 ≤ 1 + m := by nlinarith
  have hq : 1 / 16 ≤ 1 - m := by nlinarith
  set z := y - m with hz
  have hz2 : |z| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have key : ∀ u v : ℝ, 0 ≤ u → 1 / 16 ≤ v → |u - v| = |z| →
      u * Real.log (u / v) ≤ (u - v) + (u - v) ^ 2 / (2 * v) + 4096 * |z| ^ 3 := by
    intro u v hu hv huv
    have hv0 : 0 < v := by linarith
    set x := (u - v) / v with hx
    have hxu : u = v * (1 + x) := by rw [hx]; field_simp; ring
    have huv' : u / v = 1 + x := by rw [hx]; field_simp; ring
    have e : u - v = v * x := by rw [hxu]; ring
    have hx16 : |x| ≤ 16 * |z| := by
      rw [hx, abs_div, huv, abs_of_pos hv0, div_le_iff₀ hv0]
      nlinarith [abs_nonneg z]
    have hb : u * Real.log (u / v) ≤ u * (x - x ^ 2 / 2 + x ^ 3 / 3) := by
      rcases hu.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [huv']
        refine mul_le_mul_of_nonneg_left (log_one_add_le ?_) hu
        have := div_pos h0 hv0
        rw [huv'] at this; linarith
    have e2 : u * (x - x ^ 2 / 2 + x ^ 3 / 3) =
        (u - v) + (u - v) ^ 2 / (2 * v) + v * x * (x ^ 2 * (-1 / 6 + x / 3)) := by
      rw [e, hxu]; field_simp; ring
    rw [e2] at hb
    refine hb.trans (add_le_add le_rfl ?_)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← e, huv, abs_mul, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
    have h5 : |(-1 / 6 + x / 3)| ≤ 11 := by
      have := abs_le.1 (hx16.trans (mul_le_mul_of_nonneg_left hz2 (by norm_num)))
      rw [abs_le]; constructor <;> linarith
    have h6 : |x| ^ 2 ≤ (16 * |z|) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx16 2
    calc |z| * (|x| ^ 2 * |(-1 / 6 + x / 3)|) ≤ |z| * ((16 * |z|) ^ 2 * 11) := by gcongr
      _ ≤ 4096 * |z| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg z) 3]
  have e1 := key (1 + y) (1 + m) (by linarith) hp (by rw [hz]; congr 1; ring)
  have e2 := key (1 - y) (1 - m) (by linarith) hq (by rw [hz, ← abs_neg]; congr 1; ring)
  have e3 : z ^ 2 / (2 * (1 - m ^ 2)) =
      ((1 + y - (1 + m)) + (1 + y - (1 + m)) ^ 2 / (2 * (1 + m)) +
        ((1 - y - (1 - m)) + (1 - y - (1 - m)) ^ 2 / (2 * (1 - m)))) / 2 := by
    have : 0 < 1 + m := by linarith
    have : 0 < 1 - m := by linarith
    rw [show 1 - m ^ 2 = (1 + m) * (1 - m) by ring, hz]
    field_simp; ring
  rw [e3]; unfold klB; linarith

end CriticalMixing.IsingUpper
