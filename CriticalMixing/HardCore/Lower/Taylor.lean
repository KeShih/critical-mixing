import CriticalMixing.HardCore.Lower.Basic

/-!
# Two-sided Taylor bounds for `(1+t) log (1+t) - t`

Used in the lower bound (W4): the quadratic terms cancel at criticality and the cubic terms have the right sign.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- `(1+t) log (1+t) - t`. -/
def xi (t : ℝ) : ℝ := ell (1 + t) - t

lemma xi_hasDerivAt {t : ℝ} (ht : -1 < t) : HasDerivAt xi (log (1 + t)) t := by
  have h0 : (1 + t) ≠ 0 := by linarith
  have e1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have e := (e1.mul (e1.log h0)).sub (hasDerivAt_id t)
  refine e.congr_deriv ?_
  field_simp; ring

lemma xi_zero : xi 0 = 0 := by simp [xi, ell]

lemma log_lower_right {t : ℝ} (h0 : 0 ≤ t) : t - t ^ 2 / 2 ≤ log (1 + t) := by
  have h1 := le_log_one_add_of_nonneg h0
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg h0 3]

/-- A function with nonnegative derivative to the right of `0` and nonpositive derivative to the left
is nonnegative when it vanishes at `0`. -/
lemma nonneg_of_deriv_sign {f f' : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hr : ∀ t ∈ Set.Icc 0 b, 0 ≤ f' t) (hl : ∀ t ∈ Set.Icc a 0, f' t ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 ≤ f t := by
  rcases le_total 0 t with h | h
  · have hs : ∀ s ∈ Set.Icc 0 t, s ∈ Set.Icc a b := fun s hs => ⟨ha.trans hs.1, hs.2.trans ht.2⟩
    have key : MonotoneOn f (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs' => (hd s (hs s hs')).continuousAt.continuousWithinAt)
        (fun s hs' =>
          (hd s (hs s (interior_subset hs'))).differentiableAt.differentiableWithinAt) ?_
      intro s hs'
      have hs' := interior_subset hs'
      rw [(hd s (hs s hs')).deriv]
      exact hr s ⟨hs'.1, hs'.2.trans ht.2⟩
    have := key (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    rwa [h0] at this
  · have hs : ∀ s ∈ Set.Icc t 0, s ∈ Set.Icc a b := fun s hs => ⟨ht.1.trans hs.1, hs.2.trans hb⟩
    have key : AntitoneOn f (Set.Icc t 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        (fun s hs' => (hd s (hs s hs')).continuousAt.continuousWithinAt)
        (fun s hs' =>
          (hd s (hs s (interior_subset hs'))).differentiableAt.differentiableWithinAt) ?_
      intro s hs'
      have hs' := interior_subset hs'
      rw [(hd s (hs s hs')).deriv]
      exact hl s ⟨ht.1.trans hs'.1, hs'.2⟩
    have := key (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    rwa [h0] at this

/-- Second order bounds for the logarithm, with the sign of `t`. -/
lemma log_taylor_aux {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (0 ≤ t → t - t ^ 2 / 2 ≤ log (1 + t) ∧ log (1 + t) ≤ t - t ^ 2 / 2 + 4 * t ^ 3) ∧
    (t ≤ 0 → log (1 + t) ≤ t - t ^ 2 / 2 ∧ t - t ^ 2 / 2 + 4 * t ^ 3 ≤ log (1 + t)) := by
  -- `g(t) = log (1+t) - t + t²/2` has derivative `t² / (1+t)`
  have hg : ∀ s : ℝ, -1 < s → HasDerivAt (fun s => log (1 + s) - s + s ^ 2 / 2) (s ^ 2 / (1 + s)) s := by
    intro s hs
    have h0 : (1 + s) ≠ 0 := by linarith
    have e1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have e := ((e1.log h0).sub (hasDerivAt_id s)).add ((hasDerivAt_pow 2 s).div_const 2)
    refine e.congr_deriv ?_
    field_simp; ring
  have hh : ∀ s : ℝ, -1 < s →
      HasDerivAt (fun s => log (1 + s) - s + s ^ 2 / 2 - 4 * s ^ 3) (s ^ 2 / (1 + s) - 12 * s ^ 2) s := by
    intro s hs
    refine ((hg s hs).sub ((hasDerivAt_pow 3 s).const_mul 4)).congr_deriv ?_
    push_cast; ring
  have mono : ∀ a b : ℝ, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 →
      log (1 + a) - a + a ^ 2 / 2 ≤ log (1 + b) - b + b ^ 2 / 2 := by
    intro a b ha hab hb
    have key : MonotoneOn (fun s => log (1 + s) - s + s ^ 2 / 2) (Set.Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s hs => (hg s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => (hg s (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs := interior_subset hs
      rw [(hg s (by linarith [hs.1])).deriv]
      have : 0 < 1 + s := by linarith [hs.1]
      positivity
    exact key (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have anti : ∀ a b : ℝ, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 →
      log (1 + b) - b + b ^ 2 / 2 - 4 * b ^ 3 ≤ log (1 + a) - a + a ^ 2 / 2 - 4 * a ^ 3 := by
    intro a b ha hab hb
    have key : AntitoneOn (fun s => log (1 + s) - s + s ^ 2 / 2 - 4 * s ^ 3) (Set.Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (fun s hs => (hh s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs => (hh s (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hs := interior_subset hs
      rw [(hh s (by linarith [hs.1])).deriv]
      have h1 : 1 / 2 ≤ 1 + s := by linarith [hs.1]
      have h2 : s ^ 2 / (1 + s) ≤ s ^ 2 / (1 / 2) := by gcongr
      have h3 := sq_nonneg s
      linarith
    exact key (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  constructor
  · intro h
    have h1 := mono 0 t (by norm_num) h ht.2
    have h2 := anti 0 t (by norm_num) h ht.2
    norm_num at h1 h2
    constructor <;> linarith
  · intro h
    have h1 := mono t 0 ht.1 h (by norm_num)
    have h2 := anti t 0 ht.1 h (by norm_num)
    norm_num at h1 h2
    constructor <;> linarith

lemma xi_lower {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    t ^ 2 / 2 - t ^ 3 / 6 ≤ xi t := by
  have := nonneg_of_deriv_sign (f := fun t => xi t - (t ^ 2 / 2 - t ^ 3 / 6))
    (f' := fun t => log (1 + t) - (t - t ^ 2 / 2)) (a := -(1 / 2)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by simp [xi_zero])
    (fun s hs => by
      refine ((xi_hasDerivAt (by linarith [hs.1])).sub
        (((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv ?_
      push_cast; ring)
    (fun s hs => by
      have := ((log_taylor_aux ⟨by linarith [hs.1], hs.2⟩).1 hs.1).1
      linarith)
    (fun s hs => by
      have := ((log_taylor_aux ⟨hs.1, by linarith [hs.2]⟩).2 hs.2).1
      linarith) ht
  linarith

lemma xi_upper {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    xi t ≤ t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 := by
  have := nonneg_of_deriv_sign (f := fun t => t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 - xi t)
    (f' := fun t => t - t ^ 2 / 2 + 4 * t ^ 3 - log (1 + t)) (a := -(1 / 2)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by simp [xi_zero])
    (fun s hs => by
      refine (((((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        (hasDerivAt_pow 4 s)).sub (xi_hasDerivAt (by linarith [hs.1]))).congr_deriv ?_
      push_cast; ring)
    (fun s hs => by
      have := ((log_taylor_aux ⟨by linarith [hs.1], hs.2⟩).1 hs.1).2
      linarith)
    (fun s hs => by
      have := ((log_taylor_aux ⟨hs.1, by linarith [hs.2]⟩).2 hs.2).2
      linarith) ht
  linarith

/-- The crude quadratic bound. -/
lemma xi_quad {t : ℝ} (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) : xi t ≤ t ^ 2 := by
  refine (xi_upper ht).trans ?_
  obtain ⟨h1, h2⟩ := ht
  have e : t ^ 2 - (t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4) = t ^ 2 * (1 / 2 + t / 6 - t ^ 2) := by ring
  have h3 : 0 ≤ 1 / 2 + t / 6 - t ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg t) h3]

end CriticalMixing.HCLower
