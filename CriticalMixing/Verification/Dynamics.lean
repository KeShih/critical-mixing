import CriticalMixing.Verification.Model
import CriticalMixing.Ising.Main
import CriticalMixing.Core.HardCoreWeak

/-! Semantic checks against definitions that do not import the project. -/
open CriticalMixing
open scoped Classical ENNReal
noncomputable section

namespace MixingAudit
variable {n Δ : ℕ}

/-- The canonical single-site matrix has exactly the two explicitly enumerated moves. -/
theorem transition (w : State n → ℝ) (x y : State n) : step w x y = glauber w x y := by
  unfold step glauber
  rw [Fintype.card_fin, one_div, ← div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  let D := ∑ b : Bool, w (Function.update x v b)
  have h : w (Function.update x v true) + w (Function.update x v false) = D :=
    (Fintype.sum_bool (fun b => w (Function.update x v b))).symm
  rw [h]
  let F := fun z => if z = y then w z / D else (0 : ℝ)
  change (∑ b, F (Function.update x v b)) = _
  rw [← CriticalMixing.sum_off v x F, Finset.sum_eq_single y]
  · simp [F, D]
  · intro z _ hz
    simp [F, hz]
  · simp

theorem trajectory (w : State n → ℝ) (x : State n) (k : ℕ) :
    law w x k = (glauber w ^ k) x := by
  induction k with
  | zero => funext y; simp [law, Matrix.one_apply]
  | succ k ih =>
    funext y
    simp only [law, ih, transition, pow_succ, Matrix.mul_apply]

theorem tv_eq (w : State n → ℝ) (k : ℕ) (x : State n) :
    distance w k x = tv ((glauber w ^ k) x) (gibbs w) := by
  unfold distance tv
  rw [trajectory, one_div, ← div_eq_inv_mul]
  rfl

theorem valid [Nonempty (Fin n)] {w : State n → ℝ} (hw : IsWeight w) : Valid w := by
  refine ⟨hw.pos, hw.nonneg, hw.gibbs_law.sum_eq_one, ?_, ?_⟩
  · intro y
    have h := mean_glauber hw (fun z => if z = y then (1 : ℝ) else 0)
    simp [mean, Matrix.mulVec, dotProduct] at h
    simp only [transition]
    exact h
  · intro x hx
    refine ⟨fun v => ?_, fun k => ?_⟩
    · rw [← Fintype.sum_bool (fun b => w (Function.update x v b))]
      exact fiber_pos hw.nonneg v hx.ne'
    · rw [trajectory]
      have hk := suppLaw_row hw hx.ne' k
      exact ⟨hk.sum_eq_one, hk.nonneg, hk.supp⟩

theorem beta_eq (hΔ : 3 ≤ Δ) :
    Real.artanh (1 / ((Δ : ℝ) - 1)) = betaC Δ := by
  rw [one_div, ← IsingUpper.tanh_betaC hΔ, Real.artanh_tanh]

theorem edge_eq (x : State n) (e : Sym2 (Fin n)) :
    (if x e.out.1 = x e.out.2 then (1 : ℝ) else -1) =
     Sym2.lift ⟨fun u v => spin (x u) * spin (x v), fun _ _ => mul_comm _ _⟩ e := by
  have h : s(e.out.1, e.out.2) = e := by rw [Sym2.mk, e.out_eq]
  conv => rhs; rw [← h, Sym2.lift_mk]
  dsimp
  cases hu : x e.out.1 <;> cases hv : x e.out.2 <;> norm_num [spin]

theorem ising_eq (hΔ : 3 ≤ Δ) (G : Graph n) :
    ising n Δ G = isingWeight (betaC Δ) G := by
  funext x
  simp only [ising, isingWeight, beta_eq hΔ, edge_eq]

theorem activity_eq (hΔ : 3 ≤ Δ) :
    ((Δ - 1 : ℕ) : ℝ) ^ (Δ - 1) / (((Δ - 1 : ℕ) : ℝ) - 1) ^ (Δ - 1 + 1)
      = lambdaC Δ := by
  have h1 : 1 ≤ Δ := by omega
  rw [Nat.sub_add_cancel h1, Nat.cast_sub h1, Nat.cast_one, sub_sub, one_add_one_eq_two, lambdaC]

theorem hardCore_eq (hΔ : 3 ≤ Δ) (G : Graph n) :
    hardCore n Δ G = hardCoreWeight (lambdaC Δ) G := by
  funext x
  have hf : (∀ u v, x u = true → x v = true → ¬ G.Adj u v) ↔
      ∀ u v, G.Adj u v → ¬(x u = true ∧ x v = true) := by
    exact ⟨fun h a b e z => h a b z.1 z.2 e, fun h a b u v e => h a b e ⟨u,v⟩⟩
  have hp : (∏ v, if x v = true then lambdaC Δ else 1) =
      lambdaC Δ ^ (Finset.univ.filter fun v => x v = true).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  simp only [hardCore, hardCoreWeight, activity_eq hΔ, hf, hp]
  split_ifs <;> rfl

theorem rate_eq (n Δ : ℕ) :
    hardCoreRate n Δ = n * Real.log n + n * Real.sqrt ((n : ℝ) / Δ) := by
  rw [hardCoreRate, CriticalMixing.rpow_three_halves (Nat.cast_nonneg _),
    Real.sqrt_div (Nat.cast_nonneg _), mul_div_assoc, add_comm]

end MixingAudit
