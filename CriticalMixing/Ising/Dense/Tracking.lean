import CriticalMixing.Ising.Dense.Trajectory
import CriticalMixing.Shared.CompareBasic
import CriticalMixing.Core.Coupon

/-!
# Tracking block averages

The deterministic recursion does not expand squared Euclidean distance.
A bounded jump and an error of order `p²` in the drift therefore cost
order `p²` in mean square per step.
-/

noncomputable section
open Matrix Finset
open scoped Classical ENNReal

namespace CriticalMixing.IsingDense
open Shared IsingUpper.Influence

variable {p w : ℝ}

lemma advance_sq (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1) (x y a b : ℝ) :
    (advance p w x y - advance p w a b) ^ 2 ≤ (1 - p) * (x - a) ^ 2 + p * (y - b) ^ 2 := by
  have h : |w * (Real.tanh y - Real.tanh b)| ≤ |y - b| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (tanh_lip y b)
  have h' := sq_le_sq.mpr h
  have h1 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1))
    (sq_nonneg ((x - a) - w * (Real.tanh y - Real.tanh b)))
  unfold advance
  linarith only [h1, mul_le_mul_of_nonneg_left h' hp]

lemma diff_sq_bound {e d a : ℝ} (he : |e| ≤ 1) (hd : |d| ≤ 1) (ha : |a| ≤ 1)
    (h : |e - d| ≤ 12 * p ^ 2) : (e - a) ^ 2 ≤ (d - a) ^ 2 + 48 * p ^ 2 := by
  have h1 : |e + d - 2 * a| ≤ 4 := by
    rw [abs_le] at *
    constructor <;> linarith
  have h2 := mul_le_mul h h1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h2
  linarith only [(le_abs_self _).trans h2]

variable {Ω : Type} [Fintype Ω] {P : Matrix Ω Ω ℝ} {X Y : Ω → ℝ}

/-- One coordinate of a two-block comparison. -/
structure Block (P : Matrix Ω Ω ℝ) (p w : ℝ) (X Y : Ω → ℝ) : Prop where
  bounded : ∀ x, |X x| ≤ 1
  drift : ∀ x, |mean (P x) X - advance p w (X x) (Y x)| ≤ 12 * p ^ 2
  jump : ∀ x, mean (P x) (fun y => (X y - X x) ^ 2) ≤ 16 * p ^ 2

lemma Block.control (h : Block P p w X Y) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1)
    {x : Ω} (hl : IsLaw (P x)) {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    mean (P x) (fun y => (X y - advance p w a b) ^ 2) ≤
      (1 - p) * (X x - a) ^ 2 + p * (Y x - b) ^ 2 + 64 * p ^ 2 := by
  have h0 : |mean (P x) X| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (mean_const hl (-1)).symm.le.trans (mean_mono hl fun y => (abs_le.mp (h.bounded y)).1)
    · exact (mean_mono hl fun y => (abs_le.mp (h.bounded y)).2).trans (mean_const hl 1).le
  let r := advance p w a b
  have hs := diff_sq_bound h0 (advance_abs hp hp1 hw (h.bounded x)) (advance_abs (y := b) hp hp1 hw ha)
    (h.drift x)
  have hm := advance_sq hp hp1 hw (X x) (Y x) a b
  have he : mean (P x) (fun y => (X y - r) ^ 2) =
      mean (P x) (fun y => (X y - X x) ^ 2) +
        (2 * (X x - r)) * mean (P x) X + (r ^ 2 - X x ^ 2) := by
    have hf : (fun y => (X y - r) ^ 2) = (fun y => (X y - X x) ^ 2 +
        2 * (X x - r) * X y + (r ^ 2 - X x ^ 2)) := by funext; ring
    rw [hf, mean_add, mean_add, mean_mul_left, mean_const hl]
  rw [he]
  dsimp only [r]
  linarith only [hs, hm, h.jump x, sq_nonneg (mean (P x) X - X x)]

def errorAt (p w : ℝ) (X Y : Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  (X x - (orbit p w k).1) ^ 2 + (Y x - (orbit p w k).2) ^ 2

lemma error_step (hX : Block P p 1 X Y) (hY : Block P p w Y X)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1) (k : ℕ) {x : Ω} (hl : IsLaw (P x)) :
    mean (P x) (errorAt p w X Y (k + 1)) ≤ errorAt p w X Y k x + 128 * p ^ 2 := by
  obtain ⟨ha, hb⟩ := orbit_abs hp hp1 hw k
  unfold errorAt
  simp only [orbit]
  rw [mean_add]
  linarith only [hX.control hp hp1 (by simp) hl ha (orbit p w k).2,
    hY.control hp hp1 hw hl hb (orbit p w k).1]

lemma error_run [DecidableEq Ω] (hX : Block P p 1 X Y) (hY : Block P p w Y X)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : |w| ≤ 1) (hl : ∀ x, IsLaw (P x))
    {s : Ω} (hx : X s = 1) (hy : Y s = w) (hrow : ∀ m : ℕ, IsLaw ((P ^ m) s)) (k : ℕ) :
    mean ((P ^ k) s) (errorAt p w X Y k) ≤ 128 * k * p ^ 2 := by
  induction k with
  | zero =>
    simp [mean, Matrix.one_apply, errorAt, orbit, hx, hy]
  | succ k ih =>
    have he : mean ((P ^ (k + 1)) s) (errorAt p w X Y (k + 1)) =
        mean ((P ^ k) s) (fun x => mean (P x) (errorAt p w X Y (k + 1))) := by
      rw [pow_succ]
      exact (Matrix.dotProduct_mulVec ((P ^ k) s) P _).symm
    rw [he]
    refine (mean_mono (hrow k) fun x => error_step hX hY hp hp1 hw k (hl x)).trans ?_
    rw [mean_add, mean_const (hrow k), Nat.cast_add, Nat.cast_one]
    linarith

end CriticalMixing.IsingDense
