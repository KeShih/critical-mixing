import CriticalMixing.Ising.Dense.Separation
import CriticalMixing.Ising.Dense.Field

/-! # Drift and noise from single-site conditional means -/

noncomputable section
open Finset Function Matrix
open scoped Classical

namespace CriticalMixing.IsingDense
open Shared IsingUpper

variable {n : ℕ} {W : (Fin n → Bool) → ℝ} {A : Finset (Fin n)} {r : ℝ}

def mag (A : Finset (Fin n)) (r : ℝ) (x : Fin n → Bool) : ℝ :=
  r * ∑ i ∈ A, spin (x i)

lemma mag_flip (A : Finset (Fin n)) (r : ℝ) (x : Fin n → Bool) :
    mag A r (fun i => !x i) = -mag A r x := by
  simp only [mag, spin_not, sum_neg_distrib, mul_neg]

lemma mag_start (A : Finset (Fin n)) (r : ℝ) :
    mag A r (fun _ => true) = r * A.card := by simp [mag, spin]

lemma mag_le (hr : 0 ≤ r) (hl : r * A.card ≤ 1) (x : Fin n → Bool) : |mag A r x| ≤ 1 := by
  rw [mag, abs_mul, abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  simpa only [abs_spin, sum_const, nsmul_eq_mul, mul_one] using hl

lemma mag_update (hr : 0 ≤ r) (A : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    |mag A r (update x i b) - mag A r x| ≤ 2 * r := by
  rw [mag, mag, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hr, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hr
  by_cases hi : i ∈ A
  · rw [sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj]), update_self]
    exact (abs_sub _ _).trans (by rw [abs_spin, abs_spin]; norm_num)
  · rw [sum_eq_zero fun j hj => by simp [show j ≠ i by rintro rfl; contradiction]]
    norm_num

lemma mean_heat (W : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    mean (glauber W x) f = (∑ i, condExp W i f x) / n := by
  have hh := glauber_mulVec W f x
  rw [Fintype.card_fin] at hh
  exact hh

lemma heat_le (hn : 0 < n) (hw : ∀ x, 0 < W x) {x : Fin n → Bool}
    {f : (Fin n → Bool) → ℝ} {c : ℝ} (h : ∀ i b, f (update x i b) ≤ c) :
    mean (glauber W x) f ≤ c := by
  rw [mean_heat, div_le_iff₀ (by positivity)]
  have hc (i : Fin n) : condExp W i f x ≤ c := by
    rw [condExp, div_le_iff₀ (fiber_pos (fun y => (hw y).le) i (hw x).ne'),
      mul_comm, Finset.sum_mul]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h i b) (hw _).le
  simpa [mul_comm] using (sum_le_sum (s := univ) fun i _ => hc i)

def conditional (W : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (i : Fin n) :=
  condExp W i (fun y => spin (y i)) x

lemma spin_step (hn : 0 < n) (hw : ∀ x, 0 < W x) (x : Fin n → Bool) (i : Fin n) :
    mean (glauber W x) (fun y => spin (y i)) =
      (1 - (n : ℝ)⁻¹) * spin (x i) + (n : ℝ)⁻¹ * conditional W x i := by
  have hc (j : Fin n) : condExp W j (fun y => spin (y i)) x =
      spin (x i) + if i = j then conditional W x i - spin (x i) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, conditional]
      ring
    · simp only [condExp, update_of_ne hij, ← Finset.sum_mul, ite_eq_right hij, add_zero]
      rw [mul_comm, mul_div_cancel_right₀ _ (fiber_pos (fun y => (hw y).le) j (hw x).ne').ne']
  rw [mean_heat]
  simp only [hc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  have : (0 : ℝ) < n := by positivity
  field_simp
  ring

lemma mag_step (hn : 0 < n) (hw : ∀ x, 0 < W x)
    (A : Finset (Fin n)) (r : ℝ) (x : Fin n → Bool) :
    mean (glauber W x) (mag A r) = (1 - (n : ℝ)⁻¹) * mag A r x +
      (n : ℝ)⁻¹ * r * ∑ i ∈ A, conditional W x i := by
  unfold mag
  rw [mean_mul_left, mean_sum (glauber W x) A (fun i (y : Fin n → Bool) => spin (y i))]
  simp only [spin_step hn hw, sum_add_distrib, ← Finset.mul_sum]
  ring

theorem mag_block (hn : 0 < n) (hw : ∀ x, 0 < W x)
    (hr : 0 ≤ r) (hrn : r ≤ 2 * (n : ℝ)⁻¹) {w : ℝ}
    (hA : r * A.card = w) (hw1 : w ≤ 1) (Y : (Fin n → Bool) → ℝ)
    (hc : ∀ x i, i ∈ A → |conditional W x i - Real.tanh (Y x)| ≤ 12 * (n : ℝ)⁻¹) :
    Block (glauber W) (n : ℝ)⁻¹ w (mag A r) Y where
  bounded := mag_le hr (hA.le.trans hw1)
  drift x := by
    have he : mean (glauber W x) (mag A r) - advance (n : ℝ)⁻¹ w (mag A r x) (Y x) =
        (n : ℝ)⁻¹ * r * ∑ i ∈ A, (conditional W x i - Real.tanh (Y x)) := by
      rw [mag_step hn hw, advance, ← hA, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹ * r)]
    have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := A) fun i hi => hc x i hi)
    rw [sum_const, nsmul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹ * r)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (hA.le.trans hw1)
      (by positivity : 0 ≤ 12 * ((n : ℝ)⁻¹) ^ 2)]
  jump x := by
    apply heat_le hn hw
    intro i b
    have hh := (mag_update hr A x i b).trans (by linarith : 2 * r ≤ 4 * (n : ℝ)⁻¹)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hs
    linarith only [hs]

end CriticalMixing.IsingDense
