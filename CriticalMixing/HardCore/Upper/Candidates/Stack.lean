import CriticalMixing.HardCore.Upper.Interfaces
import CriticalMixing.Shared.Counting

/-!
# Local walks as stacks of labels

A walk is stored as a list with its current vertex at the head and its root at the bottom. The stacks
in `Good E` are the successful proposals of the paper's local test: simple induced paths from the root
inside the allowed set. `E.mass n p` is the probability that the proposal, which has already made the
steps in `p`, succeeds for `n` more steps. `E.Safe n p` says that no continuation by at most `n` steps
can fail.

* `mass_le_of_not_safe`, `defect_le`, `stopM_le`: the counting rule, in three forms.
* `Safe.unique`: a vertex close to the root is only reached along its direct path, unless a failure can
  be forced on the way.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : V → Prop}

/-! ## Induced paths -/

theorem isInduced_cons {u : V} {p : List V} :
    Shared.IsInduced G (u :: p) ↔ Shared.IsInduced G p ∧ ∀ w ∈ p.tail, ¬G.Adj u w := by
  constructor
  · intro h
    refine ⟨fun i j hj hij => ?_, fun w hw => ?_⟩
    · have := h (i + 1) (j + 1) (by simpa using hj) (by omega)
      simpa using this
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      have hk' : k + 2 < (u :: p).length := by simp at hk ⊢; omega
      have := h 0 (k + 2) hk' (by omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i j hj hij
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hj' : j < p.tail.length := by simp at hj ⊢; omega
      have := h2 _ (List.getElem_mem hj')
      simpa using this
    | succ i =>
      have := h1 i j (by simpa using hj) (by omega)
      simpa using this

theorem isInduced_reverse {p : List V} (h : Shared.IsInduced G p) :
    Shared.IsInduced G p.reverse := by
  intro i j hj hij hadj
  rw [List.length_reverse] at hj
  rw [List.getElem_reverse, List.getElem_reverse] at hadj
  exact h (p.length - 1 - j) (p.length - 1 - i) (by omega) (by omega) hadj.symm

/-- A simple induced path all of whose vertices are allowed. -/
structure Pth (G : SimpleGraph V) (D : V → Prop) (p : List V) : Prop where
  nodup : p.Nodup
  chain : p.IsChain G.Adj
  ind : Shared.IsInduced G p
  dom : ∀ w ∈ p, D w

theorem pth_cons_cons {u v : V} {p : List V} :
    Pth G D (u :: v :: p) ↔
      Pth G D (v :: p) ∧ G.Adj u v ∧ u ∉ v :: p ∧ (∀ w ∈ p, ¬G.Adj u w) ∧ D u := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [List.isChain_cons_cons] at h2
    rw [isInduced_cons] at h3
    rw [List.nodup_cons] at h1
    exact ⟨⟨h1.2, h2.2, h3.1, fun w hw => h4 w (List.mem_cons_of_mem _ hw)⟩, h2.1, h1.1, h3.2,
      h4 u List.mem_cons_self⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    refine ⟨List.nodup_cons.2 ⟨h6, h1⟩, List.isChain_cons_cons.2 ⟨h5, h2⟩,
      isInduced_cons.2 ⟨h3, h7⟩, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [h8, h4 w hw]

theorem pth_singleton {v : V} (h : D v) : Pth G D [v] :=
  ⟨List.nodup_singleton v, List.isChain_singleton v, fun i j hj hij => by simp at hj; omega,
    fun w hw => by rw [List.mem_singleton] at hw; exact hw ▸ h⟩

theorem Pth.tail {u : V} {p : List V} (h : Pth G D (u :: p)) : Pth G D p :=
  ⟨(List.nodup_cons.1 h.nodup).2, h.chain.tail, (isInduced_cons.1 h.ind).1,
    fun w hw => h.dom w (List.mem_cons_of_mem _ hw)⟩

theorem Pth.suffix {p q : List V} (h : Pth G D p) (hq : q <:+ p) : Pth G D q := by
  obtain ⟨s, rfl⟩ := hq
  induction s with
  | nil => exact h
  | cons a s ih => exact ih h.tail

theorem Pth.reverse {p : List V} (h : Pth G D p) : Pth G D p.reverse :=
  ⟨List.nodup_reverse.2 h.nodup,
    List.isChain_reverse.2 (h.chain.imp fun _ _ hab => SimpleGraph.Adj.symm hab),
    isInduced_reverse h.ind, fun w hw => h.dom w (List.mem_reverse.1 hw)⟩

theorem Pth.mono {D' : V → Prop} {p : List V} (h : Pth G D p) (hD : ∀ w, D w → D' w) :
    Pth G D' p :=
  ⟨h.nodup, h.chain, h.ind, fun w hw => hD w (h.dom w hw)⟩

/-! ## The proposal -/

/-- The data of a local test: the graph, the number `d` of slots, the allowed set, the vertices that
are excluded at the first step (the incoming edge of the query), and the root. -/
structure Env (V : Type) where
  G : SimpleGraph V
  d : ℕ
  D : V → Prop
  U : Finset V
  y : V

namespace Env

variable (E : Env V)

/-- Standing assumptions on a local test at a nontop query. -/
structure OK : Prop where
  two_le : 2 ≤ E.d
  degree_le : ∀ v, E.G.degree v ≤ E.d + 1
  up : ∃ u ∈ E.U, E.G.Adj E.y u
  disj : ∀ u ∈ E.U, ¬E.D u

/-- The successful stacks: allowed induced simple paths from the root. -/
def Good (p : List V) : Prop := Pth E.G E.D p ∧ p.getLast? = some E.y

/-- The original slots at a stack: every neighbour except the previous vertex. -/
def slots : List V → Finset V
  | [] => ∅
  | [v] => E.G.neighborFinset v \ E.U
  | u :: v :: _ => (E.G.neighborFinset u).erase v

/-- The probability that the proposal succeeds for `n` more steps. -/
def mass : ℕ → List V → ℝ
  | 0, p => if E.Good p then 1 else 0
  | n + 1, p => (∑ u ∈ E.slots p, mass n (u :: p)) / E.d

/-- No failure can be forced within `n` steps. -/
def Safe : ℕ → List V → Prop
  | 0, p => E.Good p
  | n + 1, p => E.Good p ∧ (E.slots p).card = E.d ∧ ∀ u ∈ E.slots p, Safe n (u :: p)

variable {E}

theorem Good.ne_nil {p : List V} (h : E.Good p) : p ≠ [] := by
  rintro rfl
  simp [Good] at h

theorem Good.tail {u v : V} {p : List V} (h : E.Good (u :: v :: p)) : E.Good (v :: p) :=
  ⟨h.1.tail, by simpa using h.2⟩

theorem Good.suffix {p q : List V} (h : E.Good p) (hq : q <:+ p) (hne : q ≠ []) : E.Good q := by
  refine ⟨h.1.suffix hq, ?_⟩
  obtain ⟨s, rfl⟩ := hq
  have := h.2
  rwa [List.getLast?_append_of_ne_nil _ hne] at this

theorem good_singleton {v : V} : E.Good [v] ↔ v = E.y ∧ E.D v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h2, h1.dom v (by simp)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨pth_singleton h, by simp⟩

theorem mem_slots_cons {u v w : V} {p : List V} :
    w ∈ E.slots (u :: v :: p) ↔ w ≠ v ∧ E.G.Adj u w := by
  simp [slots]

theorem mem_slots_singleton {v w : V} : w ∈ E.slots [v] ↔ E.G.Adj v w ∧ w ∉ E.U := by
  simp [slots]

theorem good_cons_iff {u v : V} {p : List V} :
    E.Good (u :: v :: p) ↔
      E.Good (v :: p) ∧ E.G.Adj u v ∧ u ∉ v :: p ∧ (∀ w ∈ p, ¬E.G.Adj u w) ∧ E.D u := by
  simp only [Good, pth_cons_cons, List.getLast?_cons_cons]
  tauto

/-- The last step of a successful proposal uses an original slot. -/
theorem Good.mem_slots (hE : E.OK) {u v : V} {p : List V} (h : E.Good (u :: v :: p)) :
    u ∈ E.slots (v :: p) := by
  obtain ⟨-, h2, h3, -, h5⟩ := good_cons_iff.1 h
  cases p with
  | nil => exact mem_slots_singleton.2 ⟨h2.symm, fun hu => hE.disj u hu h5⟩
  | cons w p =>
    refine mem_slots_cons.2 ⟨?_, h2.symm⟩
    rintro rfl
    simp at h3

theorem card_slots_le (hE : E.OK) {p : List V} (h : E.Good p) : (E.slots p).card ≤ E.d := by
  match p, h with
  | [], h => exact absurd rfl h.ne_nil
  | [v], h =>
    obtain ⟨rfl, -⟩ := good_singleton.1 h
    obtain ⟨u, hu, hadj⟩ := hE.up
    have h1 : E.slots [E.y] ⊆ (E.G.neighborFinset E.y).erase u := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_slots_singleton.1 hw
      refine Finset.mem_erase.2 ⟨?_, by simpa using h1⟩
      rintro rfl
      exact h2 hu
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_erase_of_mem (by simpa using hadj), SimpleGraph.card_neighborFinset_eq_degree]
    have := hE.degree_le E.y
    omega
  | u :: v :: p, h =>
    obtain ⟨-, h2, -⟩ := good_cons_iff.1 h
    simp only [slots]
    rw [Finset.card_erase_of_mem (by simpa using h2), SimpleGraph.card_neighborFinset_eq_degree]
    have := hE.degree_le u
    omega

theorem not_good_cons {u v : V} {p : List V} (h : ¬E.Good (v :: p)) : ¬E.Good (u :: v :: p) :=
  fun h' => h h'.tail

theorem mass_eq_zero (n : ℕ) {v : V} {p : List V} (h : ¬E.Good (v :: p)) :
    E.mass n (v :: p) = 0 := by
  induction n generalizing v p with
  | zero => simp [mass, h]
  | succ n ih =>
    simp only [mass]
    rw [Finset.sum_eq_zero fun u _ => ih (not_good_cons h), zero_div]

theorem mass_nonneg (n : ℕ) (p : List V) : 0 ≤ E.mass n p := by
  induction n generalizing p with
  | zero => simp only [mass]; split_ifs <;> norm_num
  | succ n ih => exact div_nonneg (Finset.sum_nonneg fun u _ => ih _) (Nat.cast_nonneg _)

theorem mass_le_one (hE : E.OK) (n : ℕ) (p : List V) : E.mass n p ≤ 1 := by
  induction n generalizing p with
  | zero => simp only [mass]; split_ifs <;> norm_num
  | succ n ih =>
    have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
    cases p with
    | nil => simp [mass, slots]
    | cons v p =>
      by_cases h : E.Good (v :: p)
      · simp only [mass]
        rw [div_le_one hd]
        refine (Finset.sum_le_sum fun u _ => ih (u :: v :: p)).trans ?_
        simpa using card_slots_le hE h
      · rw [mass_eq_zero _ h]; exact zero_le_one

theorem mass_succ_le (hE : E.OK) (n : ℕ) {v : V} {p : List V} :
    E.mass (n + 1) (v :: p) ≤ E.mass n (v :: p) := by
  have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
  induction n generalizing v p with
  | zero =>
    by_cases h : E.Good (v :: p)
    · exact (mass_le_one hE 1 _).trans (by simp [mass, h])
    · rw [mass_eq_zero _ h]; exact mass_nonneg _ _
  | succ n ih =>
    rw [mass, mass]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih) hd.le

theorem mass_antitone (hE : E.OK) {m n : ℕ} (hmn : m ≤ n) {v : V} {p : List V} :
    E.mass n (v :: p) ≤ E.mass m (v :: p) := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact (mass_succ_le hE _).trans ih

theorem Safe.good {n : ℕ} {p : List V} (h : E.Safe n p) : E.Good p := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Safe.pred {n : ℕ} {p : List V} (h : E.Safe (n + 1) p) : E.Safe n p := by
  induction n generalizing p with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, h.2.1, fun u hu => ih (h.2.2 u hu)⟩

theorem Safe.mono {m n : ℕ} (hmn : m ≤ n) {p : List V} (h : E.Safe n p) : E.Safe m p := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem mass_eq_one (hE : E.OK) {n : ℕ} {p : List V} (h : E.Safe n p) : E.mass n p = 1 := by
  induction n generalizing p with
  | zero => simp only [mass]; exact ite_eq_left h
  | succ n ih =>
    have hd : (E.d : ℝ) ≠ 0 := by have := hE.two_le; positivity
    rw [mass, Finset.sum_congr rfl fun u hu => ih (h.2.2 u hu)]
    simp [h.2.1, hd]

/-! ## The counting rule -/

/-- One slot of a successful proposal. -/
theorem mass_succ_le_slot (hE : E.OK) (n : ℕ) {u v : V} {p : List V} (h : E.Good (v :: p))
    (hu : u ∈ E.slots (v :: p)) :
    E.d * E.mass (n + 1) (v :: p) ≤ E.d - 1 + E.mass n (u :: v :: p) := by
  have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
  rw [mass, mul_div_cancel₀ _ hd.ne', ← Finset.add_sum_erase _ _ hu, add_comm]
  have h1 : ∑ x ∈ (E.slots (v :: p)).erase u, E.mass n (x :: v :: p) ≤
      ((E.slots (v :: p)).erase u).card := by
    refine (Finset.sum_le_sum fun x _ => mass_le_one hE n _).trans ?_
    simp
  have h2 : (((E.slots (v :: p)).erase u).card : ℝ) + 1 ≤ E.d := by
    have := card_slots_le hE h
    have h3 := Finset.card_erase_add_one hu
    exact_mod_cast (by omega : ((E.slots (v :: p)).erase u).card + 1 ≤ E.d)
  linarith

/-- If a failure can be forced within `n` steps, then its probability is at least `d ^ (-n)`. -/
theorem mass_le_of_not_safe (hE : E.OK) (n : ℕ) {v : V} {p : List V} (h : ¬E.Safe n (v :: p)) :
    1 / (E.d : ℝ) ^ n ≤ 1 - E.mass n (v :: p) := by
  have hd : (2 : ℝ) ≤ E.d := by exact_mod_cast hE.two_le
  have hd0 : (0 : ℝ) < E.d := by linarith
  induction n generalizing v p with
  | zero =>
    rw [mass_eq_zero 0 h]; simp
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (E.d : ℝ) ^ n := one_le_pow₀ (by linarith)
    by_cases hg : E.Good (v :: p)
    swap
    · rw [mass_eq_zero _ hg, sub_zero]
      exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
    by_cases hc : (E.slots (v :: p)).card = E.d
    · have h3 : ∃ u ∈ E.slots (v :: p), ¬E.Safe n (u :: v :: p) := by
        by_contra hcon
        push Not at hcon
        exact h ⟨hg, hc, hcon⟩
      obtain ⟨u, hu, hns⟩ := h3
      have h1 := ih hns
      have h2 := mass_succ_le_slot hE n hg hu
      rw [pow_succ, ← div_div, div_le_iff₀ hd0]
      nlinarith
    · have hlt : (E.slots (v :: p)).card + 1 ≤ E.d :=
        lt_of_le_of_ne (card_slots_le hE hg) hc
      have h1 : E.mass (n + 1) (v :: p) ≤ (E.d - 1) / E.d := by
        rw [mass]
        refine div_le_div_of_nonneg_right ?_ hd0.le
        refine (Finset.sum_le_sum fun x _ => mass_le_one hE n _).trans ?_
        have : ((E.slots (v :: p)).card : ℝ) + 1 ≤ E.d := by exact_mod_cast hlt
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      have h2 : 1 / (E.d : ℝ) ^ (n + 1) ≤ 1 / E.d := by
        refine one_div_le_one_div_of_le hd0 ?_
        rw [pow_succ]
        nlinarith
      have h3 : ((E.d : ℝ) - 1) / E.d = 1 - 1 / E.d := by field_simp
      linarith

/-- The failure probability after `p.length - 1` prescribed steps. -/
theorem defect_le (hE : E.OK) (n : ℕ) {p : List V} (h : E.Good p) {j : ℕ}
    (hj : p.length = j + 1) :
    1 - E.mass n p ≤ (E.d : ℝ) ^ j * (1 - E.mass (n + j) [E.y]) := by
  have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
  induction p generalizing n j with
  | nil => exact absurd rfl h.ne_nil
  | cons u p ih =>
    cases p with
    | nil =>
      obtain ⟨rfl, -⟩ := good_singleton.1 h
      obtain rfl : j = 0 := by simpa using hj.symm
      simp
    | cons v p =>
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨p.length, by simpa using hj.symm⟩
      have h1 := ih (n + 1) h.tail (j := j) (by simpa using hj)
      have h2 := mass_succ_le_slot hE n h.tail (h.mem_slots hE)
      have h3 : 1 - E.mass n (u :: v :: p) ≤ E.d * (1 - E.mass (n + 1) (v :: p)) := by linarith
      refine h3.trans ?_
      rw [pow_succ', mul_assoc, show n + (j + 1) = n + 1 + j by ring]
      exact mul_le_mul_of_nonneg_left h1 hd.le

/-- The counting rule for the stopped walks of `TreeComparison`. The words satisfying `Inv` are
attached to stacks by `st`, and a word is bad exactly when a failure can be forced within `n` steps at
its stack. The probability of meeting a bad word is at most `d ^ n` times a failure probability. -/
theorem stopM_le (hE : E.OK) (n : ℕ) {S : List V → Finset V} {Bad : List V → Prop}
    (st : List V → List V) (Inv : List V → Prop) (hne : ∀ v, Inv v → st v ≠ [])
    (h1 : ∀ v, Inv v → (Bad v ↔ ¬E.Safe n (st v)))
    (h2 : ∀ v, Inv v → ¬Bad v → ∀ i ∈ S v,
      Inv (v ++ [i]) ∧ st (v ++ [i]) = i :: st v ∧ i ∈ E.slots (st v)) :
    ∀ (k : ℕ) (v : List V), Inv v →
      stopM E.d S Bad k v ≤ (E.d : ℝ) ^ n * (1 - E.mass (n + k) (st v)) := by
  have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
  have hbad : ∀ (k : ℕ) (v : List V), Inv v → Bad v →
      1 ≤ (E.d : ℝ) ^ n * (1 - E.mass (n + k) (st v)) := fun k v hv hb => by
    have hns := (h1 v hv).1 hb
    obtain ⟨a, q, hq⟩ := List.exists_cons_of_ne_nil (hne v hv)
    rw [hq] at hns ⊢
    have h3 := mass_le_of_not_safe hE n hns
    have h4 := mass_antitone hE (Nat.le_add_right n k) (v := a) (p := q)
    rw [div_le_iff₀' (by positivity)] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [stopM]
    split_ifs with hb
    · exact hbad 0 v hv hb
    · exact mul_nonneg (by positivity) (sub_nonneg.2 (mass_le_one hE _ _))
  | succ k ih =>
    intro v hv
    simp only [stopM]
    split_ifs with hb
    · exact hbad (k + 1) v hv hb
    · have hsafe : E.Safe n (st v) := by
        by_contra hcon
        exact hb ((h1 v hv).2 hcon)
      have hsub : S v ⊆ E.slots (st v) := fun i hi => (h2 v hv hb i hi).2.2
      rw [div_le_iff₀ hd]
      calc ∑ i ∈ S v, stopM E.d S Bad k (v ++ [i])
          ≤ ∑ i ∈ S v, (E.d : ℝ) ^ n * (1 - E.mass (n + k) (i :: st v)) :=
            Finset.sum_le_sum fun i hi => by
              obtain ⟨h3, h4, -⟩ := h2 v hv hb i hi
              rw [← h4]
              exact ih _ h3
        _ ≤ ∑ i ∈ E.slots (st v), (E.d : ℝ) ^ n * (1 - E.mass (n + k) (i :: st v)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
              mul_nonneg (by positivity) (sub_nonneg.2 (mass_le_one hE _ _))
        _ = (E.d : ℝ) ^ n * ((E.slots (st v)).card -
              ∑ i ∈ E.slots (st v), E.mass (n + k) (i :: st v)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
        _ ≤ (E.d : ℝ) ^ n * (1 - E.mass (n + (k + 1)) (st v)) * E.d := by
            have h5 : E.mass (n + (k + 1)) (st v) * E.d =
                ∑ i ∈ E.slots (st v), E.mass (n + k) (i :: st v) := by
              rw [← Nat.add_assoc, mass, div_mul_cancel₀ _ hd.ne']
            have h6 : ((E.slots (st v)).card : ℝ) ≤ E.d := by
              exact_mod_cast card_slots_le hE hsafe.good
            rw [mul_assoc, sub_mul, h5, one_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Vertices near the root are reached only directly -/

/-- No failure can be forced within `n` steps from any nonempty prefix of the proposal. -/
def AllSafe (E : Env V) (n : ℕ) (p : List V) : Prop := ∀ q, q <:+ p → q ≠ [] → E.Safe n q

theorem allSafe_cons {n : ℕ} {u : V} {p : List V} :
    E.AllSafe n (u :: p) ↔ E.Safe n (u :: p) ∧ E.AllSafe n p := by
  constructor
  · intro h
    exact ⟨h _ (List.suffix_refl _) (by simp), fun q hq hne =>
      h q (hq.trans (List.suffix_cons u p)) hne⟩
  · rintro ⟨h1, h2⟩ q hq hne
    rcases List.suffix_cons_iff.1 hq with rfl | hq
    exacts [h1, h2 q hq hne]

theorem AllSafe.mono {m n : ℕ} (hmn : m ≤ n) {p : List V} (h : E.AllSafe n p) : E.AllSafe m p :=
  fun q hq hne => (h q hq hne).mono hmn

theorem AllSafe.suffix {n : ℕ} {p q : List V} (h : E.AllSafe n p) (hq : q <:+ p) :
    E.AllSafe n q := fun r hr hne => h r (hr.trans hq) hne

/-- If no failure can be forced within `n` steps along `p`, then `p` reaches a vertex at distance at
most `n` from the root only by its direct path. -/
theorem AllSafe.unique {n : ℕ} {p q : List V} (hp : E.AllSafe n p) (hq : E.Good q)
    (hlen : q.length ≤ n + 1) (hpq : p.head? = q.head?) : p = q := by
  induction q generalizing p n with
  | nil => exact absurd rfl hq.ne_nil
  | cons a q ih =>
    obtain ⟨p, rfl⟩ : ∃ p', p = a :: p' := by
      cases p with
      | nil => simp at hpq
      | cons b p => simp at hpq; exact ⟨p, by rw [hpq]⟩
    have hpg : E.Good (a :: p) := (hp _ (List.suffix_refl _) (by simp)).good
    cases q with
    | nil =>
      obtain ⟨rfl, -⟩ := good_singleton.1 hq
      cases p with
      | nil => rfl
      | cons c p =>
        have h1 : E.y ∈ c :: p := List.mem_of_getLast? (by simpa using hpg.2)
        exact absurd h1 (List.nodup_cons.1 hpg.1.nodup).1
    | cons b q =>
      have hab : a ∉ b :: q := (List.nodup_cons.1 hq.1.nodup).1
      cases p with
      | nil =>
        obtain ⟨rfl, -⟩ := good_singleton.1 hpg
        exact absurd (List.mem_of_getLast? (by simpa using hq.2)) hab
      | cons c p =>
        by_cases hcb : c = b
        · subst hcb
          rw [ih (hp.suffix (List.suffix_cons _ _)) hq.tail (by simp at hlen ⊢; omega) rfl]
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hlen; omega⟩
          have hb : b ∈ E.slots (a :: c :: p) :=
            mem_slots_cons.2 ⟨fun h => hcb h.symm, (good_cons_iff.1 hq).2.1⟩
          have hs : E.Safe m (b :: a :: c :: p) :=
            (hp _ (List.suffix_refl _) (by simp)).2.2 b hb
          have := ih (p := b :: a :: c :: p) (n := m)
            (allSafe_cons.2 ⟨hs, hp.mono (Nat.le_succ m)⟩) hq.tail (by simp at hlen ⊢; omega) rfl
          exfalso
          apply hab
          rw [← this]
          simp

end Env

end CriticalMixing.HardCoreUpper
