import CriticalMixing.Verification.Activities

noncomputable section
open CriticalMixing CriticalMixing.HardCoreUpper
open Matrix Finset Function
open scoped Classical ENNReal
namespace MixingAudit
variable {n Δ : ℕ} {G : Graph n} {ℓ : Fin n → ℝ}

theorem tv_le_one {p q : State n → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    tv p q ≤ 1 := by
  unfold tv
  have h := sum_le_sum (s := univ) (f := fun x => |p x - q x|) (g := fun x => p x + q x)
    fun x _ => by rw [abs_le]; constructor <;> linarith [hp.nonneg x, hq.nonneg x]
  rw [sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one] at h
  linarith

theorem tv_mixture (w : State n → ℝ) (x : State n) (j k : ℕ)
    (hp : IsLaw ((glauber w ^ j) x)) :
    tv ((glauber w ^ (j + k)) x) (gibbs w) ≤
      ∑ y, (glauber w ^ j) x y * tv ((glauber w ^ k) y) (gibbs w) := by
  let p := (glauber w ^ j) x
  let Q := glauber w ^ k
  let q := gibbs w
  have e : ∀ z, (glauber w ^ (j + k)) x z - q z = ∑ y, p y * (Q y z - q z) := by
    intro z
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← Finset.sum_mul, show ∑ y, p y = 1 from hp.sum_eq_one, one_mul, pow_add, Matrix.mul_apply]
  unfold tv
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, sum_comm (f := fun y z => p y * |Q y z - q z|)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (by norm_num)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (show 0 ≤ p y from hp.nonneg _)]

def Good (ℓ : Fin n → ℝ) (y : State n) : Prop :=
  ∀ i, y i = true → 1 / (n : ℝ) ^ 4 ≤ ℓ i

theorem after_burn [Nonempty (Fin n)] (hn4 : (4 : ℝ) ≤ n)
    (G : Graph n) (hl : ∀ i, 0 ≤ ℓ i) (x : State n) (hx : hcW G ℓ x ≠ 0)
    (k : ℕ) (hgood : ∀ y, hcW G ℓ y ≠ 0 → Good ℓ y →
        tv ((glauber (hcW G ℓ) ^ k) y) (gibbs (hcW G ℓ)) ≤ 1/8) :
    tv ((glauber (hcW G ℓ) ^ (⌈4 * ((n : ℝ) * Real.log n)⌉₊ + k)) x) (gibbs (hcW G ℓ)) ≤ 1/4 := by
  let w := hcW G ℓ
  let j := ⌈4 * ((n : ℝ) * Real.log n)⌉₊
  let p := (glauber w ^ j) x
  let b := (1 / (n : ℝ) ^ 4)
  let e := fun i y => if ℓ i < b then ind i y else (0 : ℝ)
  have hn : (0 : ℝ) < n := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hw := hcWeightOK G hl
  have hp : SuppLaw w p := suppLaw_row hw hx j
  have he : ∀ i y, 0 ≤ e i y := fun i y => by unfold e ind; split_ifs <;> norm_num
  have h1 : Real.exp (-(j : ℝ) / n) ≤ b := by
    have hj : 4 * ((n : ℝ) * Real.log n) ≤ j := Nat.le_ceil _
    refine (Real.exp_le_exp.2 (show -(j : ℝ) / n ≤ -(4 * Real.log n) by
      rw [div_le_iff₀ hn]; linarith)).trans (le_of_eq ?_)
    have hlog : Real.log ((n : ℝ) ^ 4) = 4 * Real.log n := by rw [Real.log_pow]; norm_num
    rw [Real.exp_neg, ← hlog, Real.exp_log (by positivity)]
    exact (one_div _).symm
  have h2 : ∀ i ∈ (@univ (Fin n) _), (∑ y, p y * e i y) ≤ 2*b := by
    intro i _
    by_cases hi : ℓ i < b
    · simp only [e, hi, ite_true]
      exact (occupied_after G hl i hx j).trans (by linarith)
    · simp only [e, ite_eq_right hi, mul_zero, sum_const_zero]
      positivity
  have h3 : ∀ y ∈ univ, p y * tv ((glauber w ^ k) y) (gibbs w) ≤
      p y * (1/8) + ∑ i, p y * e i y := by
    intro y _
    by_cases hy : w y = 0
    · simp [hp.supp _ hy]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg y)
    by_cases h : Good ℓ y
    · exact (hgood y hy h).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => he i y))
    · have h4 := tv_le_one (suppLaw_row hw hy k).toIsLaw hw.gibbs_law.toIsLaw
      unfold Good at h
      push Not at h
      obtain ⟨i, hiy, hi⟩ := h
      have h5 := single_le_sum (f := fun u => e u y) (fun u _ => he u y) (mem_univ i)
      have h6 : e i y = 1 := by simp [e, show ℓ i < b from hi, ind, hiy]
      refine h4.trans ?_
      linarith
  refine (tv_mixture w x j k hp.toIsLaw).trans ((sum_le_sum h3).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, Finset.sum_comm]
  refine (add_le_add_right (sum_le_sum h2) _).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (4 : ℝ)^3 ≤ (n : ℝ)^3 := by gcongr
  unfold b
  field_simp
  nlinarith

end MixingAudit
