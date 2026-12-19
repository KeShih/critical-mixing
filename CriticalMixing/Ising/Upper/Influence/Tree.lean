import CriticalMixing.Shared.Counting

/-!
# The recursion tree: descendants, discounted sums and prefixes

A node of the recursion from `u` is a simple path stored with the *current vertex at the head* and the root at the
end, as in `Recursion/Nodes.lean`.

* `ch G x`: labels of the children of `x`. `desc G k x`: descendants of `x` at depth `k`.
* `acc G b n F x = ∑_{k < n} b ^ k ∑_{y ∈ desc G k x} F y`.
* `pre x i`: the suffix of `x` with `i + 1` entries, the node at position `i` of the path `x`.
* `sum_pre_le`: the extension lemma. A function of the prefixes, summed over all paths with `m` edges,
  costs at most its sum over the nodes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The labels of the children of a node. -/
def ch (G : SimpleGraph V) : List V → Finset V
  | [] => ∅
  | a :: l => univ.filter fun y => G.Adj a y ∧ y ∉ a :: l

/-- A nonempty simple path. -/
def IsNode (G : SimpleGraph V) (x : List V) : Prop := x.Nodup ∧ x.IsChain G.Adj ∧ x ≠ []

theorem mem_ch {a y : V} {l : List V} : y ∈ ch G (a :: l) ↔ G.Adj a y ∧ y ∉ a :: l := by simp [ch]

theorem isNode_singleton (u : V) : IsNode G [u] := ⟨by simp, by simp, by simp⟩

theorem IsNode.cons {x : List V} {y : V} (hx : IsNode G x) (hy : y ∈ ch G x) : IsNode G (y :: x) := by
  cases x with
  | nil => simp [ch] at hy
  | cons a l =>
    obtain ⟨h1, h2⟩ := mem_ch.1 hy
    exact ⟨List.nodup_cons.2 ⟨h2, hx.1⟩, List.isChain_cons_cons.2 ⟨h1.symm, hx.2.1⟩, by simp⟩

theorem IsNode.mem_ch {a y : V} {l : List V} (h : IsNode G (y :: a :: l)) : y ∈ ch G (a :: l) :=
  Influence.mem_ch.2 ⟨(List.isChain_cons_cons.1 h.2.1).1.symm, (List.nodup_cons.1 h.1).1⟩

theorem IsNode.of_suffix {x y : List V} (hy : IsNode G y) (h : x <:+ y) (hx : x ≠ []) : IsNode G x :=
  ⟨hy.1.sublist h.sublist, hy.2.1.suffix h, hx⟩

theorem ch_subset_erase {a p : V} {l : List V} :
    ch G (a :: p :: l) ⊆ (G.neighborFinset a).erase p := by
  intro y hy
  obtain ⟨h1, h2⟩ := mem_ch.1 hy
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h2 (by simp [h]), h1⟩

theorem card_erase_le (hG : ∀ v, G.degree v ≤ d + 1) {a p : V} {l : List V}
    (hx : IsNode G (a :: p :: l)) : ((G.neighborFinset a).erase p).card ≤ d := by
  have h : G.Adj a p := (List.isChain_cons_cons.1 hx.2.1).1
  rw [Finset.card_erase_of_mem (by simpa using h), G.card_neighborFinset_eq_degree]
  have := hG a
  omega

/-- A nonroot node has at most `d` children. -/
theorem card_ch_le (hG : ∀ v, G.degree v ≤ d + 1) {x : List V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) : (ch G x).card ≤ d := by
  match x, hx, h2 with
  | a :: p :: l, hx, _ => exact (Finset.card_le_card ch_subset_erase).trans (card_erase_le hG hx)

/-! ### Descendants -/

/-- The descendants of `x` at depth `k`. -/
def desc (G : SimpleGraph V) : ℕ → List V → Finset (List V)
  | 0, x => {x}
  | k + 1, x => (ch G x).biUnion fun c => desc G k (c :: x)

theorem suffix_of_mem_desc {k : ℕ} : ∀ {x y : List V}, y ∈ desc G k x →
    x <:+ y ∧ y.length = x.length + k := by
  induction k with
  | zero => intro x y h; simp only [desc, mem_singleton] at h; subst h; simp
  | succ k ih =>
    intro x y h
    simp only [desc, mem_biUnion] at h
    obtain ⟨c, -, h⟩ := h
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨(List.suffix_cons c x).trans h1, by rw [h2, List.length_cons]; omega⟩

theorem isNode_of_mem_desc {k : ℕ} : ∀ {x y : List V}, IsNode G x → y ∈ desc G k x → IsNode G y := by
  induction k with
  | zero => intro x y hx h; simp only [desc, mem_singleton] at h; exact h ▸ hx
  | succ k ih =>
    intro x y hx h
    simp only [desc, mem_biUnion] at h
    obtain ⟨c, hc, h⟩ := h
    exact ih (hx.cons hc) h

theorem mem_desc_of_suffix {k : ℕ} : ∀ {x y : List V}, x ≠ [] → IsNode G y → x <:+ y →
    y.length = x.length + k → y ∈ desc G k x := by
  induction k with
  | zero =>
    intro x y _ _ h hl
    rw [desc, mem_singleton]
    exact (h.eq_of_length (by omega)).symm
  | succ k ih =>
    rintro x y hx hy ⟨w, rfl⟩ hl
    rcases List.eq_nil_or_concat w with rfl | ⟨w', c, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hy hl ⊢
      have hs : c :: x <:+ w' ++ [c] ++ x := ⟨w', by simp⟩
      have hn := hy.of_suffix hs (by simp)
      rw [desc, mem_biUnion]
      refine ⟨c, ?_, ih (by simp) hy hs (by rw [hl, List.length_cons]; omega)⟩
      cases x with
      | nil => exact absurd rfl hx
      | cons a l => exact hn.mem_ch

theorem mem_desc {k : ℕ} {x y : List V} (hx : IsNode G x) :
    y ∈ desc G k x ↔ IsNode G y ∧ x <:+ y ∧ y.length = x.length + k :=
  ⟨fun h => ⟨isNode_of_mem_desc hx h, suffix_of_mem_desc h⟩,
    fun h => mem_desc_of_suffix hx.2.2 h.1 h.2.1 h.2.2⟩

theorem suffix_eq_of_length {x y z : List V} (hx : x <:+ z) (hy : y <:+ z)
    (h : x.length = y.length) : x = y :=
  (List.suffix_of_suffix_length_le hx hy h.le).eq_of_length h

/-- Sums over depth `k + 1` start at the children of the node. -/
theorem sum_desc_succ (k : ℕ) (x : List V) (F : List V → ℝ) :
    ∑ y ∈ desc G (k + 1) x, F y = ∑ c ∈ ch G x, ∑ y ∈ desc G k (c :: x), F y := by
  rw [desc, Finset.sum_biUnion]
  intro c _ c' _ hcc'
  refine Finset.disjoint_left.2 fun y h1 h2 => hcc' ?_
  exact (List.cons.inj (suffix_eq_of_length (suffix_of_mem_desc h1).1 (suffix_of_mem_desc h2).1
    (by simp))).1

/-- Sums over depth `k + 1` end at the children of the nodes at depth `k`. -/
theorem sum_desc_succ' (k : ℕ) : ∀ (x : List V) (F : List V → ℝ),
    ∑ y ∈ desc G (k + 1) x, F y = ∑ y ∈ desc G k x, ∑ c ∈ ch G y, F (c :: y) := by
  induction k with
  | zero => intro x F; rw [sum_desc_succ]; simp [desc]
  | succ k ih =>
    intro x F
    rw [sum_desc_succ, sum_desc_succ]
    exact Finset.sum_congr rfl fun c _ => ih _ F

/-- Below a nonroot node there are at most `d ^ k` nodes at depth `k`. -/
theorem card_desc_le (hG : ∀ v, G.degree v ≤ d + 1) (k : ℕ) : ∀ {x : List V}, IsNode G x →
    2 ≤ x.length → (desc G k x).card ≤ d ^ k := by
  induction k with
  | zero => intro x _ _; simp [desc]
  | succ k ih =>
    intro x hx h2
    rw [desc, pow_succ, mul_comm]
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (card_ch_le hG hx h2))
    exact ih (hx.cons hc) (by rw [List.length_cons]; omega)

/-! ### Discounted sums over descendants -/

/-- The discounted sum of `F` over the descendants at depth less than `n`. -/
def acc (G : SimpleGraph V) (b : ℝ) (n : ℕ) (F : List V → ℝ) (x : List V) : ℝ :=
  ∑ k ∈ range n, b ^ k * ∑ y ∈ desc G k x, F y

variable {b : ℝ}

theorem acc_zero (F : List V → ℝ) (x : List V) : acc G b 0 F x = 0 := by simp [acc]

theorem acc_succ (n : ℕ) (F : List V → ℝ) (x : List V) :
    acc G b (n + 1) F x = F x + b * ∑ c ∈ ch G x, acc G b n F (c :: x) := by
  unfold acc
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp [desc]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_desc_succ, ← Finset.mul_sum, pow_succ]; ring

theorem acc_nonneg (hb : 0 ≤ b) {n : ℕ} {F : List V → ℝ} {x : List V}
    (h : ∀ k, ∀ y ∈ desc G k x, 0 ≤ F y) : 0 ≤ acc G b n F x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hb _) (Finset.sum_nonneg fun y hy => h k y hy)

theorem acc_mono (hb : 0 ≤ b) {n : ℕ} {F F' : List V → ℝ} {x : List V}
    (h : ∀ k, ∀ y ∈ desc G k x, F y ≤ F' y) : acc G b n F x ≤ acc G b n F' x :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y hy => h k y hy) (pow_nonneg hb _)

theorem acc_le_acc (hb : 0 ≤ b) {n n' : ℕ} (hn : n ≤ n') {F : List V → ℝ} {x : List V}
    (h : ∀ k, ∀ y ∈ desc G k x, 0 ≤ F y) : acc G b n F x ≤ acc G b n' F x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ =>
    mul_nonneg (pow_nonneg hb _) (Finset.sum_nonneg fun y hy => h k y hy)

theorem acc_add (n : ℕ) (F F' : List V → ℝ) (x : List V) :
    acc G b n (fun y => F y + F' y) x = acc G b n F x + acc G b n F' x := by
  unfold acc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_add_distrib, mul_add]

theorem acc_mul (n : ℕ) (c : ℝ) (F : List V → ℝ) (x : List V) :
    acc G b n (fun y => c * F y) x = c * acc G b n F x := by
  unfold acc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]; ring

theorem acc_sum {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → List V → ℝ) (x : List V) :
    acc G b n (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, acc G b n (F i) x := by
  unfold acc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]

/-- The total weight below a nonroot node is at most one at each depth. -/
theorem acc_le_of_le_one (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) {F : List V → ℝ}
    (hF : ∀ y, F y ≤ 1) {x : List V} (hx : IsNode G x) (h2 : 2 ≤ x.length) :
    acc G (d : ℝ)⁻¹ n F x ≤ n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ k ∈ range n, ((d : ℝ)⁻¹) ^ k * ∑ y ∈ desc G k x, F y ≤ 1 := by
    intro k _
    have h1 : ∑ y ∈ desc G k x, F y ≤ (d : ℝ) ^ k := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => hF y).trans ?_
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast card_desc_le hG k hx h2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow, inv_mul_cancel₀ hd'.ne', one_pow]
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- One descendant at depth `k < n` is counted with weight `b ^ k`. -/
theorem le_acc (hb : 0 ≤ b) {n k : ℕ} (hk : k < n) {F : List V → ℝ} {x y : List V}
    (h : ∀ k, ∀ y ∈ desc G k x, 0 ≤ F y) (hy : y ∈ desc G k x) : b ^ k * F y ≤ acc G b n F x := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => b ^ k * ∑ y ∈ desc G k x, F y)
    (fun k _ => mul_nonneg (pow_nonneg hb _) (Finset.sum_nonneg fun y hy => h k y hy))
    (Finset.mem_range.2 hk))
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (h k) hy) (pow_nonneg hb _)

/-! ### Levels below the root -/

theorem desc_root (u : V) (m : ℕ) : desc G m [u] = Shared.pathsTo G u m := by
  ext y
  rw [mem_desc (isNode_singleton u), Shared.mem_pathsTo]
  constructor
  · rintro ⟨h1, ⟨w, rfl⟩, h3⟩
    exact ⟨h1.1, h1.2.1, by simp, by simpa [add_comm] using h3⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hy : y ≠ [] := by rintro rfl; simp at h3
    refine ⟨⟨h1, h2, hy⟩, ⟨y.dropLast, ?_⟩, by simpa [add_comm] using h4⟩
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h3
    simp

theorem level_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (u : V) {m : ℕ} (hm : 1 ≤ m) :
    ((d : ℝ)⁻¹) ^ m * (desc G m [u]).card ≤ ((d : ℝ) + 1) / d := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ((desc G (m + 1) [u]).card : ℝ) ≤ (d + 1) * (d : ℝ) ^ m := by
    rw [desc_root]; exact_mod_cast Shared.card_pathsTo_le hG u m
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [pow_succ]; field_simp

/-- Sums over the levels by current vertex. -/
theorem sum_levels_head (u : V) (N : ℕ) (F : V → ℝ) (f : List V → ℝ)
    (hf : ∀ a l, f (a :: l) = F a) :
    ∑ m ∈ range (N + 1), ((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u], f x =
      ∑ v, Shared.pathWeight G d N v u * F v := by
  have h : ∀ m, ∑ x ∈ desc G m [u], f x = ∑ v, ((Shared.simplePaths G v u m).card : ℝ) * F v := by
    intro m
    rw [desc_root, Shared.pathsTo, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun l hl => ?_
      have h3 := (Shared.mem_simplePaths.1 hl).2.2.1
      cases l with
      | nil => simp at h3
      | cons a l => rw [hf]; simp at h3; rw [h3]
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun l h1 h2 => ?_
      exact hxy (Option.some_injective _ ((Shared.mem_simplePaths.1 h1).2.2.1.symm.trans
        (Shared.mem_simplePaths.1 h2).2.2.1))
  simp_rw [h, Shared.pathWeight, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => ?_
  rw [inv_pow]; ring

/-! ### Prefixes of a path -/

/-- The node at position `i` of the path `x`, for `i < x.length`. -/
def pre (x : List V) (i : ℕ) : List V := x.drop (x.length - 1 - i)

theorem pre_suffix (x : List V) (i : ℕ) : pre x i <:+ x := List.drop_suffix _ _

theorem length_pre {x : List V} {i : ℕ} (hi : i < x.length) : (pre x i).length = i + 1 := by
  rw [pre, List.length_drop]; omega

theorem pre_ne_nil {x : List V} {i : ℕ} (hi : i < x.length) : pre x i ≠ [] := fun h => by
  have := length_pre hi; rw [h] at this; simp at this

theorem pre_top (x : List V) : pre x (x.length - 1) = x := by simp [pre]

theorem pre_cons (c : V) {x : List V} {i : ℕ} (hi : i < x.length) : pre (c :: x) i = pre x i := by
  unfold pre
  rw [show (c :: x).length - 1 - i = (x.length - 1 - i) + 1 by rw [List.length_cons]; omega,
    List.drop_succ_cons]

theorem pre_cons_top (c : V) (x : List V) : pre (c :: x) x.length = c :: x := by simp [pre]

theorem pre_suffix_pre {x : List V} {i j : ℕ} (hij : i ≤ j) (hj : j < x.length) :
    pre x i <:+ pre x j :=
  List.suffix_of_suffix_length_le (pre_suffix x i) (pre_suffix x j)
    (by rw [length_pre hj, length_pre (hij.trans_lt hj)]; omega)

theorem pre_of_suffix {x z : List V} {i : ℕ} (hz : z <:+ x) (hi : i < z.length) : pre x i = pre z i :=
  suffix_eq_of_length (pre_suffix x i) ((pre_suffix z i).trans hz)
    (by rw [length_pre hi, length_pre (hi.trans_le hz.length_le)])

/-- The node at position `i + 1` is a child of the node at position `i`. -/
theorem pre_succ {x : List V} {i : ℕ} (hi : i + 1 < x.length) : ∃ v, pre x (i + 1) = v :: pre x i := by
  have h1 := length_pre hi
  have h2 := pre_suffix_pre (Nat.le_succ i) hi
  match h : pre x (i + 1), h1, h2 with
  | v :: t, h1, h2 =>
    refine ⟨v, ?_⟩
    congr 1
    refine suffix_eq_of_length (List.suffix_cons v t) h2 ?_
    rw [length_pre (by omega)]; simpa using h1

theorem IsNode.pre {x : List V} (hx : IsNode G x) {i : ℕ} (hi : i < x.length) : IsNode G (pre x i) :=
  hx.of_suffix (pre_suffix x i) (pre_ne_nil hi)

/-- **The extension lemma.** -/
theorem sum_pre_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (u : V) {h : List V → ℝ}
    (h0 : ∀ x, 0 ≤ h x) (m : ℕ) :
    ((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u], ∑ i ∈ Icc 1 m, h (pre x i) ≤
      ∑ l ∈ Icc 1 m, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], h x := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), sum_desc_succ']
    have e : ∀ x ∈ desc G m [u], ∀ c ∈ ch G x, ∑ i ∈ Icc 1 (m + 1), h (pre (c :: x) i) =
        ∑ i ∈ Icc 1 m, h (pre x i) + h (c :: x) := by
      intro x hx c _
      have hl := (suffix_of_mem_desc hx).2
      simp only [List.length_cons, List.length_nil] at hl
      rw [Finset.sum_Icc_succ_top (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [pre_cons c (by have := (Finset.mem_Icc.1 hi).2; omega)]
      · rw [show m + 1 = x.length by omega, pre_cons_top]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun c hc => e x hx c hc,
      sum_desc_succ']
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [mul_add]
    refine add_le_add (le_trans ?_ ih) le_rfl
    rw [pow_succ, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
    have hl := (suffix_of_mem_desc hx).2
    simp only [List.length_cons, List.length_nil] at hl
    have hs : 0 ≤ ∑ i ∈ Icc 1 m, h (pre x i) := Finset.sum_nonneg fun _ _ => h0 _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hc : ((ch G x).card : ℝ) ≤ d := by
        exact_mod_cast card_ch_le hG (isNode_of_mem_desc (isNode_singleton u) hx) (by omega)
      rw [inv_mul_le_iff₀ hd']
      exact mul_le_mul_of_nonneg_right hc hs

end CriticalMixing.IsingUpper.Influence
