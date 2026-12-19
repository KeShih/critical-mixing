import CriticalMixing.Ising.Dense.Rate

/-!
# A comparison trajectory for two blocks

The two block averages have the same denominator. The smaller block
therefore starts at its relative size `w`.
-/

noncomputable section
namespace CriticalMixing.IsingDense
open IsingUpper.Influence

def advance (p w x y : ℝ) : ℝ := (1 - p) * x + p * w * Real.tanh y

def orbit (p w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, w)
  | k + 1 => (advance p 1 (orbit p w k).1 (orbit p w k).2,
      advance p w (orbit p w k).2 (orbit p w k).1)

variable {p w g : ℝ}

lemma advance_abs {x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : |w| ≤ 1) (hx : |x| ≤ 1) : |advance p w x y| ≤ 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1), abs_mul, abs_mul, abs_of_nonneg hp]
  have h := (mul_le_of_le_one_left (abs_nonneg _) hw).trans (Real.abs_tanh_lt_one y).le
  rw [mul_assoc p]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp1)]

lemma orbit_abs (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1) (k : ℕ) :
    |(orbit p w k).1| ≤ 1 ∧ |(orbit p w k).2| ≤ 1 := by
  induction k with
  | zero => simpa [orbit]
  | succ k ih =>
    rw [orbit]
    exact ⟨advance_abs hp hp1 (by simp) ih.1, advance_abs hp hp1 hw ih.2⟩

lemma tanh_ge_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.tanh x := by
  have h := IsingUpper.artanh_sq_le (Real.abs_tanh_lt_one x)
  rw [Real.artanh_tanh] at h
  have hp := IsingUpper.one_sub_sq_pos (Real.abs_tanh_lt_one x)
  have ha := (le_div_iff₀ hp).mp h
  have ht : 0 ≤ Real.tanh x := by simpa using tanh_mono' hx
  have hb : x ≤ (1 + x ^ 2) * Real.tanh x := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [ha, mul_nonneg (sq_nonneg x) (sq_nonneg (Real.tanh x)),
      mul_nonneg (sq_nonneg (x ^ 2)) (sq_nonneg (Real.tanh x))]
  have hc : Real.tanh x ≤ x := by
    have hc := tanh_lip x 0
    simpa [abs_of_nonneg hx, abs_of_nonneg ht] using hc
  nlinarith only [hb, mul_le_mul_of_nonneg_left hc (sq_nonneg x)]

def floorPath (p g : ℝ) (k : ℕ) : ℝ := √g * Real.exp (-(6 * g * p * k))

lemma floorPath_pos (p : ℝ) (hg : 0 < g) (k : ℕ) : 0 < floorPath p g k := by
  unfold floorPath
  positivity

lemma floorPath_sq (hp : 0 ≤ p) (hg : 0 ≤ g) (k : ℕ) : floorPath p g k ^ 2 ≤ g := by
  have h : Real.exp (-(6 * g * p * k)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [floorPath, mul_pow, Real.sq_sqrt hg]
  exact mul_le_of_le_one_right hg (pow_le_one₀ (Real.exp_pos _).le h)

lemma floorPath_step (hp : 0 ≤ p) (hp1 : p ≤ 1 / 4) (hg : 0 < g) (hg1 : g ≤ 1 / 2)
    (k : ℕ) : floorPath p g (k + 1) ≤ (1 - 3 * g * p) * floorPath p g k := by
  have hu : 6 * g * p ≤ 1 := by nlinarith
  have he : Real.exp (-(6 * g * p)) ≤ 1 - 3 * g * p := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have ht : 0 ≤ 3 * g * p := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (6 * g * p))
        (by linarith : 0 ≤ 1 - 3 * g * p), mul_le_mul_of_nonneg_left hu ht]
  have h : floorPath p g (k + 1) = Real.exp (-(6 * g * p)) * floorPath p g k := by
    simp only [floorPath, Nat.cast_add, Nat.cast_one]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_right he (floorPath_pos p hg k).le

lemma tanh_floor {z : ℝ} (hz : 0 ≤ z) (hz2 : z ^ 2 ≤ g)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwg : 1 - 2 * g ≤ w) :
    (1 - 3 * g) * z ≤ Real.tanh (w * z) := by
  have hm : w * z ≤ z := mul_le_of_le_one_left hz hw1
  refine le_trans ?_ (tanh_ge_cube (mul_nonneg hw hz))
  have hc := pow_le_pow_left₀ (mul_nonneg hw hz) hm 3
  nlinarith only [hc, mul_le_mul_of_nonneg_right hwg hz, mul_le_mul_of_nonneg_right hz2 hz]

lemma orbit_lower (hp : 0 ≤ p) (hp1 : p ≤ 1 / 4) (hg : 0 < g) (hg1 : g ≤ 1 / 2)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwg : 1 - 2 * g ≤ w) (k : ℕ) :
    floorPath p g k ≤ (orbit p w k).1 ∧ w * floorPath p g k ≤ (orbit p w k).2 := by
  induction k with
  | zero =>
    have hs : √g ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    simpa [orbit, floorPath] using And.intro hs (mul_le_of_le_one_right hw hs)
  | succ k ih =>
    have hz := (floorPath_pos p hg k).le
    have ht := tanh_floor hz (floorPath_sq hp hg.le k) hw hw1 hwg
    have h1 := ht.trans (tanh_mono' ih.2)
    have h2 := ht.trans (tanh_mono' ((mul_le_of_le_one_left hz hw1).trans ih.1))
    have he := floorPath_step hp hp1 hg hg1 k
    have hm : 0 ≤ 1 - p := by linarith
    rw [orbit]
    dsimp only [advance]
    constructor
    · nlinarith only [he, mul_le_mul_of_nonneg_left ih.1 hm, mul_le_mul_of_nonneg_left h1 hp]
    · nlinarith only [mul_le_mul_of_nonneg_left he hw, mul_le_mul_of_nonneg_left ih.2 hm,
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hp hw)]

lemma floorPath_large {n : ℕ} (hn : 0 < n) (Δ k : ℕ)
    (hk : (k : ℝ) < 1 / 8192 * antiRate n Δ) :
    1 / (2 * √(n : ℝ)) ≤ floorPath (n : ℝ)⁻¹ (gap n Δ) k ^ 2 := by
  have hg := gap_pos hn Δ
  have hn' : (0 : ℝ) < n := by positivity
  have hs := scale_pos n Δ
  have hlog := scale_log_nonneg n Δ
  rw [rate_eq hn Δ] at hk
  have hu : 12 * gap n Δ * (n : ℝ)⁻¹ * k ≤ Real.log 2 + Real.log (antiScale n Δ) := by
    calc
      _ ≤ 12 * gap n Δ * (n : ℝ)⁻¹ *
          (1 / 8192 * (n / gap n Δ * (1 + Real.log (antiScale n Δ)))) :=
        mul_le_mul_of_nonneg_left hk.le (by positivity)
      _ = 12 / 8192 * (1 + Real.log (antiScale n Δ)) := by field_simp
      _ ≤ _ := by linarith [Real.log_two_gt_d9]
  have he := Real.exp_le_exp.mpr hu
  rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hs, scale_eq hn] at he
  rw [floorPath, mul_pow, Real.sq_sqrt hg.le, sq (Real.exp _), ← Real.exp_add,
    show (-(6 * gap n Δ * (n : ℝ)⁻¹ * k) + -(6 * gap n Δ * (n : ℝ)⁻¹ * k)) =
      -(12 * gap n Δ * (n : ℝ)⁻¹ * k) by ring, Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
  linarith

lemma time_noise {n k : ℕ} (hn : 0 < n) (Δ : ℕ)
    (hk : (k : ℝ) < 1 / 8192 * antiRate n Δ) :
    128 * k * ((n : ℝ)⁻¹) ^ 2 < (1 / (2 * √(n : ℝ))) * (1 / 4) := by
  have ht := hk.trans_le (mul_le_mul_of_nonneg_left (rate_le hn Δ) (by norm_num))
  rw [rpow_three_halves (by positivity)] at ht
  have h : (0 : ℝ) < n := by positivity
  have hm := mul_lt_mul_of_pos_right ht (show 0 < √(n : ℝ) by positivity)
  rw [mul_assoc (1 / 8192 : ℝ), mul_assoc (n : ℝ), ← sq, Real.sq_sqrt h.le] at hm
  field_simp
  nlinarith

end CriticalMixing.IsingDense
