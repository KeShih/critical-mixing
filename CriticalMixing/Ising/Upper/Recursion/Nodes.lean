import CriticalMixing.Ising.Upper.Recursion.Marginal
import CriticalMixing.Shared.Counting

/-!
# The recursion along simple paths from a root

**Convention.** A node of the recursion from `u` is a simple path that starts at `u`, stored as the list of
its vertices with the *current vertex at the head and the root `u` at the end*. So the children of
`v :: p` are the nodes `w :: v :: p`, the parent of a node is its tail, and the nodes at depth `j` are
`Shared.pathsTo G u j`. Those with current vertex `v` are `Shared.simplePaths G v u j`.

The vertices are ordered once and for all by `univ.toList`, and the neighbours of a vertex inherit that
order. All definitions below depend on the graph and the couplings only, except `nodeMean`.

* `cut G p`: the graph without the edges at the vertices of `p`.
* `kids G p`, `children G p`: the labels of the children, as an ordered list and as a finset.
* `shift J G p`: the total artificial field `±J` collected along `p`.
* `nodeMean J G S τ g p`: the magnetization `M` at the node `p`.

* `artanh_nodeMean`: the recursion at a free node.
* `nodeMean_of_mem`: a pinned node has magnetization `±1`.
* `abs_shift_le`: at a nonroot node with `k` children the shift is at most `q (d - k)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Definitions -/

/-- The graph `G` without the edges at the vertices of `p`. -/
def cut (G : SimpleGraph V) : List V → SimpleGraph V
  | [] => G
  | v :: p => (cut G p).deleteIncidenceSet v

/-- The labels of the children of a node, in the fixed order of the vertices. -/
def kids (G : SimpleGraph V) : List V → List V
  | [] => []
  | v :: p => (univ : Finset V).toList.filter fun w => (cut G p).Adj v w

/-- The labels of the children of a node, as a finset. -/
def children (G : SimpleGraph V) (p : List V) : Finset V := (kids G p).toFinset

/-- The artificial fields collected along the path to a node. -/
def shift (J : Sym2 V → ℝ) (G : SimpleGraph V) : List V → V → ℝ
  | [] => 0
  | [_] => 0
  | w :: v :: p => switchField J v (kids G (v :: p)) ((kids G (v :: p)).idxOf w) (shift J G (v :: p))

/-- The magnetization at a node: the mean at the current vertex, after the earlier vertices have been
deleted and the artificial fields have been added to `g`. -/
def nodeMean (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) :
    List V → ℝ
  | [] => 0
  | v :: p => smean (pinLaw J (cut G p) S τ fun x => g x + shift J G (v :: p) x) v

variable {J : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

@[simp] theorem cut_nil : cut G [] = G := rfl

@[simp] theorem cut_cons (v : V) (p : List V) : cut G (v :: p) = (cut G p).deleteIncidenceSet v := rfl

theorem cut_adj {p : List V} {x y : V} : (cut G p).Adj x y ↔ G.Adj x y ∧ x ∉ p ∧ y ∉ p := by
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [cut_cons, SimpleGraph.deleteIncidenceSet_adj, ih]
    simp only [List.mem_cons, not_or]; tauto

theorem kids_nodup (p : List V) : (kids G p).Nodup := by
  cases p with
  | nil => exact List.nodup_nil
  | cons v p => exact (Finset.nodup_toList _).filter _

theorem mem_kids {v w : V} {p : List V} : w ∈ kids G (v :: p) ↔ (cut G p).Adj v w := by
  simp [kids]

/-- For a simple path, the children are the neighbours of the current vertex off the path. -/
theorem mem_children {v w : V} {p : List V} (hv : v ∉ p) :
    w ∈ children G (v :: p) ↔ G.Adj v w ∧ w ∉ v :: p := by
  rw [children, List.mem_toFinset, mem_kids, cut_adj, List.mem_cons, not_or]
  exact ⟨fun h => ⟨h.1, h.1.ne', h.2.2⟩, fun h => ⟨h.1, hv, h.2.2⟩⟩

theorem card_children (p : List V) : (children G p).card = (kids G p).length :=
  List.toFinset_card_of_nodup (kids_nodup p)

/-- A child of a simple path is a simple path. -/
theorem cons_mem_pathsTo {u v w : V} {p : List V} {j : ℕ} (hp : v :: p ∈ Shared.pathsTo G u j) :
    w :: v :: p ∈ Shared.pathsTo G u (j + 1) ↔ w ∈ children G (v :: p) := by
  rw [Shared.mem_pathsTo] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [mem_children (List.nodup_cons.1 h1).1, Shared.mem_pathsTo, List.nodup_cons,
    List.isChain_cons_cons, List.getLast?_cons_cons]
  constructor
  · rintro ⟨h, h', -, -⟩
    exact ⟨h'.1.symm, h.1⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨h', h1⟩, ⟨h.symm, h2⟩, h3, by simpa using h4⟩

/-! ### The recursion -/

theorem switchField_add (J : Sym2 V → ℝ) (i : V) (l : List V) (k : ℕ) (g h : V → ℝ) :
    switchField J i l k (fun x => g x + h x) = fun x => g x + switchField J i l k h x := by
  funext x; unfold switchField; ring

/-- The mean at a child in terms of the fields at its parent. -/
theorem nodeMean_child (v : V) (p : List V) {k : ℕ} (hk : k < (kids G (v :: p)).length) :
    nodeMean J G S τ g ((kids G (v :: p))[k] :: v :: p) =
      smean (pinLaw J ((cut G p).deleteIncidenceSet v) S τ
        (switchField J v (kids G (v :: p)) k fun x => g x + shift J G (v :: p) x))
        (kids G (v :: p))[k] := by
  rw [switchField_add]
  simp only [nodeMean, shift, cut_cons]
  rw [(kids_nodup (v :: p)).idxOf_getElem]

/-- A sum over the ordered children is a sum over the finset of the children. -/
theorem sum_kids (p : List V) (F : V → ℝ) :
    ∑ k : Fin (kids G p).length, F (kids G p)[k] = ∑ w ∈ children G p, F w := by
  rw [children, List.sum_toFinset _ (kids_nodup p), ← Fin.sum_univ_fun_getElem]
  rfl

/-- **The recursion at a free node.** The message of a child `w` is `artanh (tanh J · M)`, also when
`w` is pinned. -/
theorem artanh_nodeMean {v : V} (hv : v ∉ S) (p : List V) :
    Real.artanh (nodeMean J G S τ g (v :: p)) = g v + shift J G (v :: p) v +
      ∑ w ∈ children G (v :: p),
        Real.artanh (Real.tanh (J s(v, w)) * nodeMean J G S τ g (w :: v :: p)) := by
  rw [← sum_kids (v :: p) fun w =>
    Real.artanh (Real.tanh (J s(v, w)) * nodeMean J G S τ g (w :: v :: p))]
  have h := marginalRecursion V J (cut G p) S τ (fun x => g x + shift J G (v :: p) x) v hv
    (kids G (v :: p)) (kids_nodup _) fun w => mem_kids
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
  have h2 := nodeMean_child (J := J) (S := S) (τ := τ) (g := g) v p k.2
  simp only [Fin.getElem_fin]
  rw [h2]

theorem nodeMean_singleton (u : V) : nodeMean J G S τ g [u] = smean (pinLaw J G S τ g) u := by
  simp [nodeMean, shift]

theorem abs_nodeMean_le (p : List V) : |nodeMean J G S τ g p| ≤ 1 := by
  cases p with
  | nil => simp [nodeMean]
  | cons v p => exact abs_smean_le_one pinLaw_isLaw v

/-- A pinned node has the magnetization of the pin. -/
theorem nodeMean_of_mem {v : V} (hv : v ∈ S) (p : List V) :
    nodeMean J G S τ g (v :: p) = spin (τ v) :=
  smean_of_mem pinLaw_isLaw (fun _ h => pinLaw_eq_zero h) hv

/-- The mean at a free vertex is not `±1`. -/
theorem abs_smean_lt_one (J : Sym2 V → ℝ) (G : SimpleGraph V) (τ : V → Bool) (g : V → ℝ) {v : V}
    (hv : v ∉ S) : |smean (pinLaw J G S τ g) v| < 1 := by
  have hp : IsLaw (pinLaw J G S τ g) := pinLaw_isLaw
  have key : ∀ b : Bool, 0 < ∑ σ, pinLaw J G S τ g σ * if σ v = b then 1 else 0 := fun b => by
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (hp.nonneg σ) (by split_ifs <;> norm_num))
      ⟨Function.update τ v b, mem_univ _, ?_⟩
    rw [Function.update_self, ite_eq_left rfl, mul_one]
    exact pinLaw_pos ((agree_update hv τ b).2 (Agree.refl S τ))
  have h1 := key true
  have h2 := key false
  rw [sum_mul_spin_fun hp v fun b' => if b' = true then 1 else 0] at h1
  rw [sum_mul_spin_fun hp v fun b' => if b' = false then 1 else 0] at h2
  simp at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem abs_nodeMean_lt {v : V} (hv : v ∉ S) (p : List V) : |nodeMean J G S τ g (v :: p)| < 1 :=
  abs_smean_lt_one J _ τ _ hv

/-! ### The size of the artificial fields -/

theorem abs_switch_term (J : Sym2 V → ℝ) {q : ℝ} (hq : ∀ e, |J e| ≤ q) (v x : V) {l : List V}
    (hl : l.Nodup) (k : ℕ) :
    |(if x ∈ l.take k then J s(v, x) else 0) - if x ∈ l.drop (k + 1) then J s(v, x) else 0| ≤
      if x ∈ l then q else 0 := by
  have h0 : 0 ≤ q := (abs_nonneg _).trans (hq s(v, x))
  by_cases h1 : x ∈ l.take k
  · have h2 : x ∉ l.drop (k + 1) := fun h => List.disjoint_take_drop hl (Nat.le_succ k) h1 h
    simpa [h1, h2, List.mem_of_mem_take h1] using hq _
  · by_cases h2 : x ∈ l.drop (k + 1)
    · simpa [h1, h2, List.mem_of_mem_drop h2] using hq _
    · simp only [h1, h2, ite_false, sub_zero, abs_zero]
      split_ifs <;> [exact h0; exact le_rfl]

/-- Each earlier vertex adjacent to `x` contributes at most `q` to the shift at `x`. The current vertex
does not contribute. -/
theorem abs_shift_le_card (J : Sym2 V → ℝ) (G : SimpleGraph V) {q : ℝ} (hq : ∀ e, |J e| ≤ q)
    (p : List V) : ∀ v, (v :: p).Nodup → ∀ x,
      |shift J G (v :: p) x| ≤ q * #{y ∈ p.toFinset | G.Adj y x} := by
  induction p with
  | nil => intro v _ x; simp [shift]
  | cons y p ih =>
    intro v hv x
    have hy := (List.nodup_cons.1 hv).2
    have h1 := ih y hy x
    have h2 := abs_switch_term J hq y x (kids_nodup (G := G) (y :: p)) ((kids G (y :: p)).idxOf v)
    have hy' : y ∉ p.toFinset := by simpa using (List.nodup_cons.1 hy).1
    have e : shift J G (v :: y :: p) x = shift J G (y :: p) x +
        ((if x ∈ (kids G (y :: p)).take ((kids G (y :: p)).idxOf v) then J s(y, x) else 0) -
        if x ∈ (kids G (y :: p)).drop ((kids G (y :: p)).idxOf v + 1) then J s(y, x) else 0) := by
      simp only [shift, switchField]; ring
    have h3 : (if x ∈ kids G (y :: p) then q else 0) ≤ if G.Adj y x then q else 0 := by
      have h0 : 0 ≤ q := (abs_nonneg _).trans (hq s(y, x))
      by_cases h : x ∈ kids G (y :: p)
      · rw [ite_eq_left h, ite_eq_left (cut_adj.1 (mem_kids.1 h)).1]
      · rw [ite_eq_right h]; split_ifs <;> [exact h0; exact le_rfl]
    rw [e, List.toFinset_cons, Finset.filter_insert]
    refine (abs_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans ?_)
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hy'])]
      push_cast; linarith
    · simp

/-- The predecessor gives no shift at the current vertex. -/
theorem shift_self (J : Sym2 V → ℝ) (G : SimpleGraph V) {v w : V} {p : List V}
    (hw : w ∈ children G (v :: p)) : shift J G (w :: v :: p) w = shift J G (v :: p) w := by
  have hw' : w ∈ kids G (v :: p) := by simpa [children] using hw
  have hk := List.idxOf_lt_length_of_mem hw'
  obtain ⟨-, -, h3, h4⟩ := switch_aux (kids_nodup (G := G) (v :: p)) hk w
  rw [List.getElem_idxOf hk] at h3 h4
  simp only [shift, switchField, ite_eq_right h3, ite_eq_right h4]; ring

/-- **The shift bound.** At a nonroot node the total artificial field at the current vertex is at most
`q (d - k)`, where `k` is the number of its children and the degrees are at most `d + 1`. -/
theorem abs_shift_le (J : Sym2 V → ℝ) {q : ℝ} (hq : ∀ e, |J e| ≤ q) {d : ℕ}
    (hG : ∀ v, G.degree v ≤ d + 1) {v w : V} {p : List V} (hp : (w :: v :: p).Nodup)
    (hw : G.Adj v w) :
    (children G (w :: v :: p)).card ≤ d ∧
      |shift J G (w :: v :: p) w| ≤ q * (d - (children G (w :: v :: p)).card) := by
  have h0 : 0 ≤ q := (abs_nonneg _).trans (hq s(v, w))
  have hwp := (List.nodup_cons.1 hp).1
  have hvp := (List.nodup_cons.1 (List.nodup_cons.1 hp).2).1
  have hw' : w ∈ children G (v :: p) := (mem_children hvp).2 ⟨hw, hwp⟩
  set A := p.toFinset.filter fun y => G.Adj y w with hA
  have hd1 : Disjoint A (children G (w :: v :: p)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1 : y ∈ p := by simpa using (Finset.mem_filter.1 hy).1
    exact ((mem_children hwp).1 hy').2 (by simp [h1])
  have hd2 : v ∉ A ∪ children G (w :: v :: p) := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun h => hvp (by simpa using (Finset.mem_filter.1 h).1),
      fun h => ((mem_children hwp).1 h).2 (by simp)⟩
  have hsub : insert v (A ∪ children G (w :: v :: p)) ⊆ G.neighborFinset w := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hw.symm
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact (Finset.mem_filter.1 hy).2.symm
      · exact ((mem_children hwp).1 hy).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hd2, Finset.card_union_of_disjoint hd1,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hc2 : A.card + (children G (w :: v :: p)).card ≤ d := by have := hG w; omega
  refine ⟨by omega, ?_⟩
  rw [shift_self J G hw']
  refine (abs_shift_le_card J G hq p v (List.nodup_cons.1 hp).2 w).trans
    (mul_le_mul_of_nonneg_left ?_ h0)
  have : (A.card : ℝ) + (children G (w :: v :: p)).card ≤ d := by exact_mod_cast hc2
  linarith

end CriticalMixing.IsingUpper
