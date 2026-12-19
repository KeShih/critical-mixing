import CriticalMixing.Verification.HittingTime
import CriticalMixing.Verification.Variants

/-!
A uniform burn-in for arbitrarily small activities. A vertex can be occupied
after k updates only if it was never touched or its last resampling accepted it.
We discard starts with an occupied site of activity below n^{-4} after burn-in.
-/
noncomputable section
open CriticalMixing CriticalMixing.HardCoreUpper
open Matrix Finset Function
open scoped Classical ENNReal
namespace MixingAudit
variable {n Δ : ℕ} {G : Graph n} {ℓ : Fin n → ℝ}

theorem vector_eq (G : Graph n) (ℓ : Fin n → ℝ) :
    vectorWeight G ℓ = hcW G ℓ := by
  funext x
  have hf : (∀ u v, x u = true → x v = true → ¬ G.Adj u v) ↔ Indep G x :=
    ⟨fun h a b e z => h a b z.1 z.2 e, fun h a b u v e => h a b e ⟨u,v⟩⟩
  simp only [vectorWeight, hcW, hf]

theorem hcWeightOK (G : Graph n) (hl : ∀ v, 0 ≤ ℓ v) : IsWeight (hcW G ℓ) :=
  ⟨hcW_nonneg G hl, sum_hcW_pos G hl⟩

theorem site_bound (hl : ∀ v, 0 ≤ ℓ v) (i : Fin n) {x : State n}
    (hx : hcW G ℓ x ≠ 0) :
    (glauber (hcW G ℓ) *ᵥ ind i) x ≤
      (1 - 1 / (n : ℝ)) * ind i x + ℓ i / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt))
  have hw := hcWeightOK G hl
  rw [glauber_mulVec, Fintype.card_fin]
  have h : ∀ v ∈ (@univ (Fin n) _), condExp (hcW G ℓ) v (ind i) x ≤
      ind i x + (if v = i then ℓ i - ind i x else 0) := by
    intro v _
    rw [condExp, div_le_iff₀ (fiber_pos hw.nonneg v hx)]
    by_cases hv : v = i
    · subst v
      rw [ite_eq_left rfl, add_sub_cancel, Fintype.sum_bool, Fintype.sum_bool]
      simp only [ind, update_self, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero]
      have h1 : hcW G ℓ (update x i true) ≤ ℓ i * hcW G ℓ (update x i false) := by
        rw [ent_hcW_update_true]
        refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg _)
        split_ifs <;> first | exact hl i | exact le_rfl
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw.nonneg _)) (hl i))
    · rw [ite_eq_right hv, add_zero, Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun b _ => by simp [ind, update_of_ne (Ne.symm hv), mul_comm])
  refine (div_le_div_of_nonneg_right (sum_le_sum h) hn.le).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  exact le_of_eq (by field_simp; ring)

theorem occupied_after [Nonempty (Fin n)] (G : Graph n)
    (hl : ∀ v, 0 ≤ ℓ v) (i : Fin n) {x : State n} (hx : hcW G ℓ x ≠ 0) (k : ℕ) :
    ∑ y, (glauber (hcW G ℓ) ^ k) x y * ind i y ≤
      Real.exp (-(k : ℝ) / n) + ℓ i := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt))
  have hn : (0 : ℝ) < n := by linarith
  have hw := hcWeightOK G hl
  set w := hcW G ℓ
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    unfold ind
    split_ifs <;> linarith [hl i]
  | succ k ih =>
    let p := (glauber w ^ k) x
    have hp : SuppLaw w p := suppLaw_row hw hx k
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn).2 hn1)
    rw [row_succ]
    change (p ᵥ* glauber w) ⬝ᵥ ind i ≤ _
    rw [← dotProduct_mulVec]
    have h2 : ∀ y ∈ univ, p y * (glauber w *ᵥ ind i) y ≤
        (1 - 1 / (n : ℝ)) * (p y * ind i y) + p y * (ℓ i / n) := by
      intro y _
      by_cases hy : w y = 0
      · simp [hp.supp _ hy]
      · refine (mul_le_mul_of_nonneg_left (site_bound hl i hy) (hp.nonneg y)).trans (le_of_eq ?_)
        ring
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih h1) _).trans ?_
    have h3 : 1 - 1 / (n : ℝ) ≤ Real.exp (-1 / (n : ℝ)) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-1 / (n : ℝ))
    rw [Nat.cast_succ, show -((k : ℝ) + 1) / n = -1 / n + -(k : ℝ) / n by ring, Real.exp_add]
    refine le_trans (le_of_eq ?_) (add_le_add_left
      (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(k : ℝ) / n)).le) (ℓ i))
    ring

end MixingAudit
