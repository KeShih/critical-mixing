import CriticalMixing.HardCore.Upper.Candidates.Stack
import CriticalMixing.HardCore.Upper.Candidates.Scalars
import CriticalMixing.HardCore.Upper.Basic

/-!
# The queries along a stack

`E.qry ρ₀ p` is the query reached from `(E.U, E.y)` by the choices in the stack `p`, with the fixed
orders `ρ₀`, and `E.val ρ₀ ℓ p` is its marginal. Along a successful proposal the label is never deleted,
so the marginals satisfy the recursion with the full activity at the label.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Env

open Candidates

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {ρ₀ : V → Ord V} {ℓ : V → ℝ}

/-- The query after the choices in the stack. -/
def qry (E : Env V) (ρ₀ : V → Ord V) : List V → St V
  | [] => (E.U, E.y)
  | [_] => (E.U, E.y)
  | u :: v :: p => child E.G (ρ₀ v) (qry E ρ₀ (v :: p)) u

/-- The marginal after the choices in the stack. -/
def val (E : Env V) (ρ₀ : V → Ord V) (ℓ : V → ℝ) (p : List V) : ℝ := pr E.G ℓ (E.qry ρ₀ p)

theorem qry_snd {u : V} {p : List V} (h : (u :: p).getLast? = some E.y) :
    (E.qry ρ₀ (u :: p)).2 = u := by
  cases p with
  | nil => simpa [qry] using h.symm
  | cons v p => rfl

theorem qry_cons {u w : V} {p : List V} :
    E.qry ρ₀ (w :: u :: p) = child E.G (ρ₀ u) (E.qry ρ₀ (u :: p)) w := rfl

theorem mem_qry {u w : V} {p : List V} (h : (u :: p).getLast? = some E.y)
    (hw : w ∈ (E.qry ρ₀ (u :: p)).1) : w ∈ E.U ∨ w ∈ p ∨ ∃ a ∈ p, E.G.Adj a w := by
  induction p generalizing u with
  | nil => exact Or.inl hw
  | cons v p ih =>
    have h' : (v :: p).getLast? = some E.y := by simpa using h
    rw [qry_cons] at hw
    simp only [child, qry_snd h', Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset] at hw
    rcases hw with hw | hw | hw
    · rcases ih h' hw with h1 | h1 | ⟨a, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
      · exact Or.inr (Or.inr ⟨a, List.mem_cons_of_mem _ h1, h2⟩)
    · exact Or.inr (Or.inl (hw ▸ List.mem_cons_self))
    · exact Or.inr (Or.inr ⟨v, List.mem_cons_self, hw.1⟩)

/-- The label of a successful proposal is not deleted: a deletion by an earlier order would give a
chord. -/
theorem notMem_qry (hD : ∀ u ∈ E.U, ¬E.D u) {u : V} {p : List V} (h : E.Good (u :: p)) :
    u ∉ (E.qry ρ₀ (u :: p)).1 := by
  cases p with
  | nil => exact fun hu => hD u hu (h.1.dom u List.mem_cons_self)
  | cons v p =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := good_cons_iff.1 h
    rw [qry_cons]
    simp only [child, qry_snd h1.2, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, lt_self_iff_false, and_false, or_false, not_or]
    refine ⟨fun hu => ?_, fun hu => h3 (hu ▸ List.mem_cons_self)⟩
    rcases mem_qry h1.2 hu with h6 | h6 | ⟨a, h6, h7⟩
    · exact hD u h6 h5
    · exact h3 (List.mem_cons_of_mem _ h6)
    · exact h4 a h6 h7.symm

theorem occ_nonneg {p : (V → Bool) → ℝ} (hp : IsLaw p) (v : V) : 0 ≤ occ p v := by
  rw [occ_eq_sum]
  exact Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hp.nonneg σ; exact le_rfl]

theorem occ_le_one {p : (V → Bool) → ℝ} (hp : IsLaw p) (v : V) : occ p v ≤ 1 := by
  rw [occ_eq_sum, ← hp.sum_eq_one]
  exact Finset.sum_le_sum fun σ _ => by split_ifs <;> [exact le_rfl; exact hp.nonneg σ]

theorem isLaw_cut (G : SimpleGraph V) (hℓ : ∀ v, 0 ≤ ℓ v) (A : Finset V) :
    IsLaw (hc G (cut ℓ A)) :=
  hc_isLaw G fun v => by unfold cut; split_ifs <;> [exact le_rfl; exact hℓ v]

theorem pr_mem_Icc (G : SimpleGraph V) (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) :
    0 ≤ pr G ℓ Q ∧ pr G ℓ Q ≤ 1 :=
  ⟨occ_nonneg (isLaw_cut G hℓ _) _, occ_le_one (isLaw_cut G hℓ _) _⟩

theorem pr_eq_zero (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {G : SimpleGraph V} {Q : St V}
    (ρ : Ord V) (h : Q.2 ∈ Q.1) : pr G ℓ Q = 0 := by
  rw [hW V G ℓ hℓ ρ Q, cut, ite_eq_left h, par_zero]

theorem pr_le_qMax (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {d : ℕ} (hd : 2 ≤ d)
    (hℓ' : ∀ v, ℓ v ≤ lamC d) {G : SimpleGraph V} (ρ : Ord V) (Q : St V) :
    pr G ℓ Q ≤ qMax d := by
  rw [hW V G ℓ hℓ ρ Q]
  refine par_le_qMax hd ?_ ?_ fun i _ => pr_mem_Icc G hℓ _
  · unfold cut; split_ifs <;> [exact le_rfl; exact hℓ _]
  · unfold cut; split_ifs <;> [exact (lamC_pos hd).le; exact hℓ' _]

theorem val_mem (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {d : ℕ} (hd : 2 ≤ d)
    (hℓ' : ∀ v, ℓ v ≤ lamC d) (p : List V) : 0 ≤ E.val ρ₀ ℓ p ∧ E.val ρ₀ ℓ p ≤ qMax d :=
  ⟨(pr_mem_Icc _ hℓ _).1, pr_le_qMax hW hℓ hd hℓ' (ρ₀ E.y) _⟩

theorem val_eq_zero (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {u : V} {p : List V}
    (h : (u :: p).getLast? = some E.y) (hu : u ∈ (E.qry ρ₀ (u :: p)).1) : E.val ρ₀ ℓ (u :: p) = 0 :=
  pr_eq_zero hW hℓ (ρ₀ u) (by rw [qry_snd h]; exact hu)

/-- Neighbours that are not slots have dead queries. -/
theorem val_not_slot (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {u w : V} {p : List V}
    (h : (u :: p).getLast? = some E.y) (hadj : E.G.Adj u w) (hw : w ∉ E.slots (u :: p)) :
    E.val ρ₀ ℓ (w :: u :: p) = 0 := by
  refine val_eq_zero hW hℓ (by simpa using h) ?_
  rw [qry_cons]
  refine Finset.mem_union_left _ ?_
  cases p with
  | nil =>
    have : w ∈ E.U := by
      by_contra hcon
      exact hw (mem_slots_singleton.2 ⟨hadj, hcon⟩)
    exact this
  | cons v p =>
    have hwv : w = v := by
      by_contra hcon
      exact hw (mem_slots_cons.2 ⟨hcon, hadj⟩)
    subst hwv
    have h' : (w :: p).getLast? = some E.y := by simpa using h
    rw [qry_cons]
    refine Finset.mem_union_right _ (Finset.mem_insert.2 (Or.inl ?_))
    rw [qry_snd h']

theorem slots_subset (u : V) (p : List V) : E.slots (u :: p) ⊆ E.G.neighborFinset u := by
  cases p with
  | nil => exact Finset.sdiff_subset
  | cons v p => exact Finset.erase_subset _ _

theorem nbrs_qry {u : V} {p : List V} (h : (u :: p).getLast? = some E.y) :
    E.G.neighborFinset (E.qry ρ₀ (u :: p)).2 = E.G.neighborFinset u := by
  ext w; simp [qry_snd h]

/-- The recursion for the marginals along a stack. -/
theorem val_rec (hW : WeitzRecursion) (hℓ : ∀ v, 0 ≤ ℓ v) {u : V} {p : List V}
    (h : (u :: p).getLast? = some E.y) :
    E.val ρ₀ ℓ (u :: p) = par (cut ℓ (E.qry ρ₀ (u :: p)).1 (E.qry ρ₀ (u :: p)).2)
      (E.slots (u :: p)) fun w => E.val ρ₀ ℓ (w :: u :: p) := by
  rw [val, hW V E.G ℓ hℓ (ρ₀ u) (E.qry ρ₀ (u :: p)), nbrs_qry h]
  refine par_subset (slots_subset u p) fun w hw hw' => ?_
  exact val_not_slot hW hℓ h (by simpa using hw) hw'

/-- The activity at the label of a successful proposal. -/
theorem cut_qry (hD : ∀ u ∈ E.U, ¬E.D u) {u : V} {p : List V} (h : E.Good (u :: p)) :
    cut ℓ (E.qry ρ₀ (u :: p)).1 (E.qry ρ₀ (u :: p)).2 = ℓ u := by
  rw [qry_snd h.2, cut, ite_eq_right (notMem_qry hD h)]



end CriticalMixing.HardCoreUpper.Env
