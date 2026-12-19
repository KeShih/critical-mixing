import CriticalMixing.Shared.Counting
import CriticalMixing.Ising.Upper.Cost.Mono
import CriticalMixing.Ising.Upper.Cost.Rounds

/-!
# The truncated product in the full graph

`procF G d N F` is a nonnegative combination of indicators that certain sets lie in `F`. Replacing each
indicator by the condition that all paths have length at most `l` gives `procT G d N l`, a product of
matrices on the full graph. Its rows and columns sum to at most `exp (108 (1 + log (l + 1)))`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function Matrix
open scoped Classical

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The path kernel of the full graph, restricted to paths of length at most `l`. -/
def ktr (G : SimpleGraph V) (s : ℝ) (l : ℕ) : Matrix V V ℝ := fun i j =>
  ∑ m ∈ range (Fintype.card V + 1), if m ≤ l then ((Shared.simplePaths G i j m).card : ℝ) * s ^ m else 0

/-- The comparison matrix of one observation, truncated. -/
def Step.tr (G : SimpleGraph V) (l : ℕ) (p : Step V) : Matrix V V ℝ := p.γ • (ktr G p.s l * inc p.e)

/-- The truncated product. -/
def procT (G : SimpleGraph V) (d : ℝ) (N l : ℕ) : Matrix V V ℝ :=
  chain (Step.tr G l) 1 (steps G.edgeFinset.toList d N N)

section Mono

/-- Entrywise `Mono`. -/
def MonoM (A : Finset V → Matrix V V ℝ) (B : ℕ → Matrix V V ℝ) : Prop :=
  ∀ i j, Mono (fun F => A F i j) fun l => B l i j

theorem mono_kernel {s : ℝ} (hs : 0 ≤ s) : MonoM (fun F => kmat G s F) (fun l => ktr G s l) := by
  intro i j
  have h : ∀ m ∈ range (Fintype.card V + 1), Mono
      (fun F => ∑ p ∈ Shared.simplePaths G i j m, s ^ m * if p.toFinset ⊆ F then 1 else 0)
      (fun l => ∑ _p ∈ Shared.simplePaths G i j m, s ^ m * if m ≤ l then 1 else 0) := fun m _ => by
    refine Mono.sum _ fun p hp => Mono.atom _ (by positivity) _ _ (le_of_eq ?_)
    obtain ⟨h1, -, -, -, h5⟩ := Shared.mem_simplePaths.1 hp
    rw [List.toFinset_card_of_nodup h1, h5]
  have e1 : (fun F => kmat G s F i j) = fun F => ∑ m ∈ range (Fintype.card V + 1),
      ∑ p ∈ Shared.simplePaths G i j m, s ^ m * if p.toFinset ⊆ F then 1 else 0 := by
    funext F
    simp only [kmat, pathKernel]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
    congr 3
    ext p
    simp [Finset.subset_iff]
  have e2 : (fun l => ktr G s l i j) = fun l => ∑ m ∈ range (Fintype.card V + 1),
      ∑ _p ∈ Shared.simplePaths G i j m, s ^ m * if m ≤ l then 1 else 0 := by
    funext l
    simp only [ktr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> simp
  rw [e1, e2]
  exact Mono.sum _ h

theorem mono_step {p : Step V} (hs : 0 ≤ p.s) (hγ : 0 ≤ p.γ) :
    MonoM (fun F => p.mat G F) (fun l => p.tr G l) := by
  intro i j
  simp only [Step.mat, Step.tr, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine Mono.const_mul (Mono.sum _ fun k _ => ?_) hγ
  have := (mono_kernel (G := G) hs i k).const_mul (inc_nonneg p.e k j)
  simpa only [mul_comm] using this

theorem mono_chain {L : List (Step V)} (h : ∀ p ∈ L, 0 ≤ p.s ∧ 0 ≤ p.γ) :
    MonoM (fun F => chain (Step.mat G F) (diagF F) L) (fun l => chain (Step.tr G l) 1 L) := by
  induction L with
  | nil =>
    intro i j
    have := Mono.atom (V := V) (if i = j then 1 else 0) (by split_ifs <;> norm_num) {i} 0 (by simp)
    have e1 : (fun F => chain (Step.mat G F) (diagF F) [] i j) =
        fun F => (if i = j then 1 else 0) * if {i} ⊆ F then 1 else 0 := by
      funext F; by_cases h1 : i = j <;> simp [chain, diagF, h1]
    have e2 : (fun l => chain (Step.tr G l) 1 [] i j) =
        fun l => (if i = j then 1 else 0) * if 0 ≤ l then 1 else 0 := by
      funext l; by_cases h1 : i = j <;> simp [chain, h1]
    change Mono (fun F => chain (Step.mat G F) (diagF F) [] i j)
      fun l => chain (Step.tr G l) 1 [] i j
    rw [e1, e2]
    exact this
  | cons p L ih =>
    have ih' := ih fun q hq => h q (by simp [hq])
    obtain ⟨h1, h2⟩ := h p (by simp)
    intro i j
    simp only [chain_cons, Matrix.add_apply, Matrix.mul_apply]
    exact (ih' i j).add (Mono.sum _ fun k _ => (mono_step h1 h2 i k).mul (ih' k j))

/-- The square of an entry of the product applied to a vector. -/
theorem mono_proc {d : ℝ} (hd : 2 ≤ d) (N : ℕ) {a : V → ℝ} (ha : ∀ j, 0 ≤ a j) (i : V) :
    Mono (fun F => (∑ j, procF G d N F i j * a j) ^ 2)
      fun l => (∑ j, procT G d N l i j * a j) ^ 2 := by
  have h : Mono (fun F => ∑ j, procF G d N F i j * a j) fun l => ∑ j, procT G d N l i j * a j := by
    refine Mono.sum _ fun j _ => ?_
    have := (mono_chain (G := G) (steps_nonneg (E := G.edgeFinset.toList) hd (le_refl N))
      i j).const_mul (ha j)
    change Mono (fun F => a j * procF G d N F i j) fun l => a j * procT G d N l i j at this
    simpa only [mul_comm] using this
  simpa only [sq] using h.mul h

end Mono

section Sums

theorem ktr_nonneg {s : ℝ} (hs : 0 ≤ s) (l : ℕ) : Nonneg (ktr G s l) := fun i j =>
  Finset.sum_nonneg fun m _ => by split_ifs <;> positivity

theorem ktr_transpose (s : ℝ) (l : ℕ) : (ktr G s l)ᵀ = ktr G s l := by
  ext i j
  simp only [Matrix.transpose_apply, ktr, Shared.card_simplePaths_comm G j i]

/-- The geometric sum that bounds the truncated kernel. -/
def geo (V : Type) [Fintype V] (l : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ range (Fintype.card V + 1), if m ≤ l then x ^ m else 0

theorem geo_nonneg (l : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geo V l x :=
  Finset.sum_nonneg fun m _ => by split_ifs <;> positivity

theorem geo_le (l : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : geo V l x ≤ Fintype.card V + 1 := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun m _ => ?_).trans (by simp)
  split_ifs
  · exact pow_le_one₀ h0 h1
  · exact zero_le_one

theorem ktr_row {d : ℕ} (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    RowLe (ktr G (x / d) l) (3 / 2 * geo V l x) := by
  intro i
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [ktr, geo]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs
  swap
  · simp
  have h1 : ∑ z, ((Shared.simplePaths G i z m).card : ℝ) / (d : ℝ) ^ m ≤ 3 / 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := Shared.sum_pathWeight_zero_le G i
      simp only [pow_zero, div_one]; linarith
    · refine (Shared.sum_pathWeight_level_le (by omega) hG i hm).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  calc ∑ z, ((Shared.simplePaths G i z m).card : ℝ) * (x / d) ^ m
      = (∑ z, ((Shared.simplePaths G i z m).card : ℝ) / (d : ℝ) ^ m) * x ^ m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The sum of the incidence matrices. -/
def lap (G : SimpleGraph V) : Matrix V V ℝ := (G.edgeFinset.toList.map inc).sum

theorem lap_nonneg : Nonneg (lap G) :=
  Nonneg.listSum fun A hA => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hA
    exact inc_nonneg e

theorem inc_transpose (e : Sym2 V) : (inc e)ᵀ = inc e := by
  ext i j; simp only [Matrix.transpose_apply, inc, mul_comm]

theorem lap_transpose : (lap G)ᵀ = lap G := by
  rw [lap, Matrix.transpose_list_sum, List.map_map]
  congr 2
  funext e
  exact inc_transpose e

theorem lap_row {D : ℕ} (hG : ∀ v, G.degree v ≤ D) : RowLe (lap G) (2 * D) := by
  intro i
  have e1 : ∀ j, lap G i j = ∑ e ∈ G.edgeFinset, inc e i j := fun j => by
    rw [lap, Finset.sum_map_toList, Matrix.sum_apply]
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ e ∈ G.edgeFinset, ∑ j, inc e i j = 2 * if i ∈ e then 1 else 0 := fun e he => by
    induction e with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      have := sum_mem_edge huv.ne fun _ => (1 : ℝ)
      simp only [mul_one] at this
      simp only [inc, ← Finset.mul_sum, this]
      ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, Finset.sum_boole]
  have e3 : (G.edgeFinset.filter fun e => i ∈ e).card = G.degree i := by
    rw [← G.card_incidenceFinset_eq_degree i, G.incidenceFinset_eq_filter i]
  rw [e3]
  have : (G.degree i : ℝ) ≤ D := by exact_mod_cast hG i
  linarith

theorem round_sum (l : ℕ) (s γ : ℝ) :
    ((round G.edgeFinset.toList s γ).map (Step.tr G l)).sum = γ • (ktr G s l * lap G) := by
  rw [lap, round, List.map_map]
  induction G.edgeFinset.toList with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, smul_add]
    rfl

variable {d : ℕ} {N l : ℕ}

/-- The bound for one round. -/
theorem round_bound (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {k : ℕ} (hk : k + 1 ≤ N)
    (hN : 36 * (Fintype.card V + 1) ≤ N) (l : ℕ) {P : Matrix V V ℝ}
    (hP : P = (((round G.edgeFinset.toList (((k : ℝ) + 1) / N / d)
      (roundFactor d N k)).map (Step.tr G l)).map (1 + ·)).prod) :
    Nonneg P ∧ RowLe P (Real.exp (36 / N * geo V l (((k : ℝ) + 1) / N))) ∧
      RowLe Pᵀ (Real.exp (36 / N * geo V l (((k : ℝ) + 1) / N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set x := ((k : ℝ) + 1) / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN0]; exact_mod_cast hk
  set γ := roundFactor d N k with hγ
  have hγ0 : 0 ≤ γ := roundFactor_nonneg hd' hk
  have hg0 := geo_nonneg (V := V) l hx0
  have hg1 := geo_le (V := V) l hx0 hx1
  set g := geo V l x with hg
  have hγ1 : γ ≤ 4 / (N * d) := by
    have h := round_cost (x := x) (x' := (k : ℝ) / N) hd' (by positivity)
      (by rw [hx]; gcongr; linarith) hx1
    refine h.trans (le_of_eq ?_)
    rw [hx]; field_simp; ring
  have hpos : ∀ A ∈ (round G.edgeFinset.toList (x / d) γ).map (Step.tr G l), Nonneg A := fun A hA => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    exact ((ktr_nonneg (by positivity) l).mul (inc_nonneg e)).smul hγ0
  have hlap := lap_row (G := G) (D := d + 1) hG
  have hker := ktr_row (G := G) hd hG hx0 l
  have hmul : γ * (3 / 2 * g * (2 * ((d + 1 : ℕ) : ℝ))) ≤ 18 / N * g := by
    push_cast
    refine (mul_le_mul_of_nonneg_right hγ1 (by positivity)).trans ?_
    have e : 4 / (N * d) * (3 / 2 * g * (2 * ((d : ℝ) + 1))) = (12 * ((d + 1) / d)) / N * g := by
      field_simp; ring
    rw [e]
    have h2 : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    gcongr
    linarith
  have hsmall : 18 / N * g ≤ 1 / 2 := by
    have h1 : (36 : ℝ) * (Fintype.card V + 1) ≤ N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]; linarith
  have hexp : (1 - 18 / N * g)⁻¹ ≤ Real.exp (36 / N * g) := by
    refine (inv_one_sub_le_exp (by positivity) hsmall).trans (le_of_eq ?_)
    congr 1; ring
  rw [hP]
  refine ⟨Nonneg.listProd hpos, (rowLe_prod hpos (by linarith) ?_).mono hexp,
    (colLe_prod hpos (by linarith) ?_).mono hexp⟩
  · rw [round_sum]
    exact (RowLe.smul hγ0 (RowLe.mul (ktr_nonneg (by positivity) l) (by positivity) hker hlap)).mono hmul
  · rw [round_sum, Matrix.transpose_smul, Matrix.transpose_mul, lap_transpose, ktr_transpose]
    refine (RowLe.smul hγ0 (RowLe.mul lap_nonneg (by positivity) hlap hker)).mono ?_
    rwa [mul_comm (2 * _) (3 / 2 * g)]

theorem steps_bound (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (hN : 36 * (Fintype.card V + 1) ≤ N) (l : ℕ) {k : ℕ} (hk : k ≤ N) :
    Nonneg (chain (Step.tr G l) 1 (steps G.edgeFinset.toList d N k)) ∧
      RowLe (chain (Step.tr G l) 1 (steps G.edgeFinset.toList d N k))
        (Real.exp (36 / N * ∑ j ∈ range k, geo V l (((j : ℝ) + 1) / N))) ∧
      RowLe (chain (Step.tr G l) 1 (steps G.edgeFinset.toList d N k))ᵀ
        (Real.exp (36 / N * ∑ j ∈ range k, geo V l (((j : ℝ) + 1) / N))) := by
  induction k with
  | zero => simpa [steps, chain] using ⟨Nonneg.one, RowLe.one⟩
  | succ k ih =>
    obtain ⟨a1, a2, a3⟩ := ih (by omega)
    obtain ⟨b1, b2, b3⟩ := round_bound hd hG hk hN l rfl
    rw [steps, chain_append, chain_eq_prod, Finset.sum_range_succ, mul_add, Matrix.transpose_mul]
    refine ⟨b1.mul a1, ?_, ?_⟩
    · rw [Real.exp_add, mul_comm (Real.exp _)]
      exact RowLe.mul b1 (Real.exp_pos _).le b2 a2
    · rw [Real.exp_add]
      exact RowLe.mul a1.transpose (Real.exp_pos _).le a3 b3

/-- **The operator bound** for the truncated product. -/
theorem procT_bound (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (hN : 36 * (Fintype.card V + 1) ≤ N) (l : ℕ) (a : V → ℝ) :
    ∑ i, (∑ j, procT G d N l i j * a j) ^ 2 ≤
      Real.exp 216 * (∑ j, a j ^ 2) * ((l : ℝ) + 1) ^ 216 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨h1, h2, h3⟩ := steps_bound hd hG hN l (le_refl N)
  have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hexp : Real.exp (36 / N * ∑ j ∈ range N, geo V l (((j : ℝ) + 1) / N)) ≤
      Real.exp 108 * ((l : ℝ) + 1) ^ 108 := by
    have e : Real.exp 108 * ((l : ℝ) + 1) ^ 108 = Real.exp (108 * (1 + Real.log (l + 1))) := by
      rw [mul_add, mul_one, Real.exp_add, ← Real.exp_log (pow_pos hl 108), Real.log_pow]
      norm_num
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have h4 := total_le (M := Fintype.card V + 1) (N := N) (l := l) (by omega)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 36 / (N : ℝ))
    refine h5.trans (le_of_eq ?_)
    field_simp; ring
  refine (schur_test h1 (Real.exp_pos _).le h2 h3 a).trans ?_
  have h6 := mul_le_mul hexp hexp (Real.exp_pos _).le (by positivity)
  refine (mul_le_mul_of_nonneg_right h6
    (Finset.sum_nonneg fun j _ => sq_nonneg (a j))).trans (le_of_eq ?_)
  have e1 : Real.exp 216 = Real.exp 108 * Real.exp 108 := by rw [← Real.exp_add]; norm_num
  rw [e1]; ring

end Sums

end CriticalMixing.IsingUpper.Cost
