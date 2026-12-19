import CriticalMixing.Ising.Upper.Recursion.Derivative

/-!
# The derivative formula (3.3)

Paths follow the convention of `Nodes.lean`: the root `u` is the *last* element of the list and the
current vertex is the head, so the nonroot nodes of a path `l` are the lists `l.drop i` for
`i + 1 < l.length`.

* `cov_div_var_eq_sum_paths`: `Cov(X_u, X_v) / Var(X_u)` is the sum of `pathProd` over the simple paths
  between `u` and `v` in the free set.
* `sum_abs_cov_div_var` bounds the absolute row sum by the sum of absolute path weights.
* `pathProd_const`: for a constant coupling, `pathProd l = t ^ |l| ∏ φ(M)` over the nonroot nodes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The simple paths with `j` edges from the root `u` with all vertices in `F`. -/
def nodesIn (G : SimpleGraph V) (F : Finset V) (u : V) (j : ℕ) : Finset (List V) :=
  (Shared.pathsTo G u j).filter fun l => ∀ v ∈ l, v ∈ F

/-- The simple paths with `j` edges from the root `u` to `v` with all vertices in `F`. -/
def pathsIn (G : SimpleGraph V) (F : Finset V) (v u : V) (j : ℕ) : Finset (List V) :=
  (Shared.simplePaths G v u j).filter fun l => ∀ x ∈ l, x ∈ F

variable {J : Sym2 V → ℝ} {G : SimpleGraph V} {S F : Finset V} {τ : V → Bool} {g : V → ℝ}

theorem mem_nodesIn {u : V} {j : ℕ} {l : List V} : l ∈ nodesIn G F u j ↔
    l.Nodup ∧ l.IsChain G.Adj ∧ l.getLast? = some u ∧ l.length = j + 1 ∧ ∀ v ∈ l, v ∈ F := by
  rw [nodesIn, Finset.mem_filter, Shared.mem_pathsTo]; tauto

theorem nodesIn_zero {u : V} (hu : u ∈ F) : nodesIn G F u 0 = {[u]} := by
  ext l
  rw [mem_nodesIn, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h3, h4, -⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h4
    simpa using h3
  · rintro rfl; simp [hu]

theorem nodesIn_eq_empty {u : V} {j : ℕ} (h : Fintype.card V ≤ j) : nodesIn G F u j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨h1, -, -, h4, -⟩ := mem_nodesIn.1 hl
  have := h1.length_le_card
  omega

theorem cons_mem_nodesIn {u v w : V} {p : List V} {j : ℕ} (hp : v :: p ∈ nodesIn G F u j) :
    w :: v :: p ∈ nodesIn G F u (j + 1) ↔ w ∈ children G (v :: p) ∧ w ∈ F := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  rw [nodesIn, Finset.mem_filter, cons_mem_pathsTo h1, List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h2⟩⟩

/-- The nodes at depth `j + 1` are the children of the nodes at depth `j`. -/
theorem sum_nodesIn_succ (u : V) (j : ℕ) (f : List V → ℝ) :
    ∑ l ∈ nodesIn G F u (j + 1), f l =
      ∑ l ∈ nodesIn G F u j, ∑ w ∈ children G l with w ∈ F, f (w :: l) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.2 :: x.1) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨l, w⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
    cases l with
    | nil => simpa using (mem_nodesIn.1 h1).2.2.1
    | cons v p => exact (cons_mem_nodesIn h1).2 (Finset.mem_filter.1 h2)
  · rintro ⟨l, w⟩ - ⟨l', w'⟩ - h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  · intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    have h3 : l.tail ∈ nodesIn G F u j :=
      Finset.mem_filter.2 ⟨Shared.tail_mem_pathsTo h1, fun v hv => h2 v (List.mem_of_mem_tail hv)⟩
    match l, h1, hl, h3 with
    | [], h1, _, _ => simp [Shared.mem_pathsTo] at h1
    | [w], h1, _, _ => simp [Shared.mem_pathsTo] at h1
    | w :: v :: p, _, hl, h3 =>
      exact ⟨⟨v :: p, w⟩, Finset.mem_sigma.2 ⟨h3, Finset.mem_filter.2 ((cons_mem_nodesIn h3).1 hl)⟩,
        rfl⟩

theorem pathsIn_eq (v u : V) (j : ℕ) :
    pathsIn G F v u j = (nodesIn G F u j).filter fun l => l.head? = some v := by
  ext l
  rw [pathsIn, Finset.mem_filter, Finset.mem_filter, Shared.mem_simplePaths, mem_nodesIn]; tauto

/-- A sum over all nodes at depth `j` is a sum over their current vertices. -/
theorem sum_pathsIn (u : V) (j : ℕ) (f : List V → ℝ) :
    ∑ v, ∑ l ∈ pathsIn G F v u j, f l = ∑ l ∈ nodesIn G F u j, f l := by
  simp_rw [pathsIn_eq, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  cases l with
  | nil => simpa using (mem_nodesIn.1 hl).2.2.1
  | cons v p => simp

/-- The formula after `N` steps, with the remainder at depth `N`. -/
theorem nodeRatio_expand {u : V} (hu : u ∉ S) (x : V) (N : ℕ) :
    nodeRatio J G S τ g [u] x =
      ∑ j ∈ range N, ∑ l ∈ pathsIn G Sᶜ x u j, pathProd J G S τ g l +
        ∑ l ∈ nodesIn G Sᶜ u N, pathProd J G S τ g l * nodeRatio J G S τ g l x := by
  induction N with
  | zero => rw [nodesIn_zero (Finset.mem_compl.2 hu)]; simp [pathProd]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, sum_nodesIn_succ, pathsIn_eq, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    cases l with
    | nil => simpa using (mem_nodesIn.1 hl).2.2.1
    | cons v p =>
      have hv : v ∉ S := Finset.mem_compl.1 ((mem_nodesIn.1 hl).2.2.2.2 v (by simp))
      rw [nodeRatio_step hv p x, mul_add, Finset.mul_sum]
      simp only [Finset.mem_compl]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun w _ => ?_)
      rw [pathProd]; ring

theorem nodeRatio_singleton (u x : V) : nodeRatio J G S τ g [u] x =
    scov (pinLaw J G S τ g) u x / svar (pinLaw J G S τ g) u := by
  rw [svar_eq pinLaw_isLaw, nodeRatio, nodeMean_singleton]
  simp [nodeCov, shift]

/-- **The derivative formula (3.3)**: the covariance ratio is the sum over the simple paths in the free
set of the products of the derivative factors at the nonroot nodes. -/
theorem cov_div_var_eq_sum_paths {u : V} (hu : u ∉ S) (v : V) :
    scov (pinLaw J G S τ g) u v / svar (pinLaw J G S τ g) u =
      ∑ j ∈ range (Fintype.card V), ∑ l ∈ pathsIn G Sᶜ v u j, pathProd J G S τ g l := by
  rw [← nodeRatio_singleton, nodeRatio_expand hu v (Fintype.card V), nodesIn_eq_empty le_rfl]
  simp

/-- The derivative formula, summed over the endpoint. -/
theorem sum_abs_cov_div_var {u : V} (hu : u ∉ S) :
    ∑ v, |scov (pinLaw J G S τ g) u v / svar (pinLaw J G S τ g) u| ≤
      ∑ j ∈ range (Fintype.card V), ∑ l ∈ nodesIn G Sᶜ u j, |pathProd J G S τ g l| := by
  simp_rw [cov_div_var_eq_sum_paths hu]
  calc _ ≤ ∑ v, ∑ j ∈ range (Fintype.card V), ∑ l ∈ pathsIn G Sᶜ v u j, |pathProd J G S τ g l| := by
          exact Finset.sum_le_sum fun v _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => sum_pathsIn u j (fun l => |pathProd J G S τ g l|)

/-! ### Bounds for the factors -/

theorem phi_mem {t y : ℝ} (ht : |t| < 1) (hy : |y| ≤ 1) : 0 ≤ phi t y ∧ phi t y ≤ 1 := by
  have h1 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).2 hy
  have h2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 ht
  have h3 : t ^ 2 * y ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have h4 : 0 < 1 - t ^ 2 * y ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg t]
  exact ⟨div_nonneg (by linarith) h4.le, (div_le_one h4).2 (by linarith)⟩

theorem tanh_le_tanh' {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  by_contra h'
  have h1 := Real.artanh_lt_artanh (Real.neg_one_lt_tanh b) (Real.tanh_lt_one a) (not_le.1 h')
  rw [Real.artanh_tanh, Real.artanh_tanh] at h1
  linarith

theorem tanh_nonneg' {a : ℝ} (h : 0 ≤ a) : 0 ≤ Real.tanh a := by
  simpa using tanh_le_tanh' h

/-- Take absolute values along each path before summing over paths. -/
theorem abs_pathProd_le {q : ℝ} (hJ : ∀ e, |J e| ≤ q) (l : List V) :
    |pathProd J G S τ g l| ≤ Real.tanh q ^ (l.length - 1) := by
  induction l with
  | nil => simp [pathProd]
  | cons w p ih =>
    cases p with
    | nil => simp [pathProd]
    | cons v p =>
      have h2 : |Real.tanh (J s(v, w))| ≤ Real.tanh q := by
        obtain ⟨hlo, hhi⟩ := abs_le.mp (hJ s(v, w))
        exact abs_le.mpr ⟨by simpa only [Real.tanh_neg] using tanh_le_tanh' hlo, tanh_le_tanh' hhi⟩
      have h3 := phi_mem (Real.abs_tanh_lt_one (J s(v, w)))
        (abs_nodeMean_le (J := J) (G := G) (S := S) (τ := τ) (g := g) (w :: v :: p))
      have h5 : |nodeWeight J G S τ g (w :: v :: p)| ≤ Real.tanh q := by
        rw [nodeWeight, abs_mul, abs_of_nonneg h3.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) h3.2).trans h2
      rw [pathProd, abs_mul, show (w :: v :: p).length - 1 = (v :: p).length - 1 + 1 by simp, pow_succ']
      exact mul_le_mul h5 ih (abs_nonneg _) ((abs_nonneg _).trans h2)

/-- For a constant coupling, the product over the nonroot nodes `l.drop i` of the path. -/
theorem pathProd_const (b : ℝ) (l : List V) :
    pathProd (fun _ => b) G S τ g l = Real.tanh b ^ (l.length - 1) *
      ∏ i ∈ range (l.length - 1), phi (Real.tanh b) (nodeMean (fun _ => b) G S τ g (l.drop i)) := by
  induction l with
  | nil => simp [pathProd]
  | cons w p ih =>
    cases p with
    | nil => simp [pathProd]
    | cons v p =>
      rw [pathProd, ih, show (w :: v :: p).length - 1 = (v :: p).length - 1 + 1 by simp,
        Finset.prod_range_succ']
      simp only [List.drop_succ_cons, List.drop_zero, nodeWeight]
      ring

end CriticalMixing.IsingUpper
