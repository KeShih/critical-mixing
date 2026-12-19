import CriticalMixing.Ising.Upper.Influence.Tree
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Missing children and clean nodes (Step 2)

* `defi d G x = d - #(children of x)`, and `sum_acc_defi_le`: the total discounted deficit, where each deficit is
  counted at most `n` times, is at most `n (d + 1)`.
* `Clean d G n x`: no node at depth less than `n` below `x` misses a child. `clean_of_acc`: this holds if
  the discounted deficit is less than `d ^ (-n)`.
* `walk_back`: from a clean node a nonbacktracking walk of length at most `n` does not return to the node's path.
* `Near`, `card_ball_le`: balls in the graph.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The number of missing children. -/
def defi (d : ℕ) (G : SimpleGraph V) (x : List V) : ℝ := d - (ch G x).card

theorem defi_nonneg (hG : ∀ v, G.degree v ≤ d + 1) {x : List V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) : 0 ≤ defi d G x :=
  sub_nonneg.2 (by exact_mod_cast card_ch_le hG hx h2)

theorem acc_defi_nonneg (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) {x : List V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) : 0 ≤ acc G (d : ℝ)⁻¹ n (defi d G) x :=
  acc_nonneg (by positivity) fun k y hy => defi_nonneg hG (isNode_of_mem_desc hx hy)
    (by rw [(suffix_of_mem_desc hy).2]; omega)

theorem length_of_mem_level {u : V} {m : ℕ} {x : List V} (hx : x ∈ desc G m [u]) :
    x.length = m + 1 := by
  have := (suffix_of_mem_desc hx).2
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem isNode_of_mem_level {u : V} {m : ℕ} {x : List V} (hx : x ∈ desc G m [u]) : IsNode G x :=
  isNode_of_mem_desc (isNode_singleton u) hx

theorem sum_shift_le (g : ℕ → ℝ) (h1 : 0 ≤ g 1) (N : ℕ) :
    ∑ l ∈ Icc 1 N, g (l + 1) ≤ ∑ l ∈ Icc 1 (N + 1), g l := by
  have h : ∑ l ∈ Icc 1 N, g (l + 1) + g 1 = ∑ l ∈ Icc 1 (N + 1), g l := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1), ← ih]
      ring
  linarith

/-- The deficits cancel between successive levels. -/
theorem sum_defi_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (u : V) (N : ℕ) :
    ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], defi d G x ≤ d + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set A : ℕ → ℝ := fun m => ((d : ℝ)⁻¹) ^ m * (desc G m [u]).card with hA
  have h1 : ∀ l, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], defi d G x = d * (A l - A (l + 1)) := by
    intro l
    have h2 := sum_desc_succ' (G := G) l [u] fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    simp only [defi, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hA]
    rw [← h2, pow_succ]
    field_simp
  have h3 : ∀ N, ∑ l ∈ Icc 1 N, (A l - A (l + 1)) = A 1 - A (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.mul_sum, h3]
  have h4 : A 1 ≤ ((d : ℝ) + 1) / d := level_le hd hG u le_rfl
  have h5 : 0 ≤ A (N + 1) := by positivity
  calc d * (A 1 - A (N + 1)) ≤ d * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_left (by linarith) hd'.le
    _ = d + 1 := by field_simp

/-- Each deficit occurs in at most `n` of the discounted sums. -/
theorem sum_acc_defi_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (u : V) (n : ℕ) : ∀ N : ℕ,
    ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], acc G (d : ℝ)⁻¹ n (defi d G) x ≤
      n * (d + 1) := by
  induction n with
  | zero => intro N; simp [acc_zero]
  | succ n ih =>
    intro N
    set g : ℕ → ℝ := fun l =>
      ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], acc G (d : ℝ)⁻¹ n (defi d G) x with hg
    have h1 : ∀ l, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x =
        ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], defi d G x + g (l + 1) := by
      intro l
      simp_rw [acc_succ, Finset.sum_add_distrib]
      rw [mul_add, hg]
      simp only
      rw [sum_desc_succ', ← Finset.mul_sum, pow_succ, mul_assoc]
    have h2 : 0 ≤ g 1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx =>
      acc_defi_nonneg hG n (isNode_of_mem_level hx) (by rw [length_of_mem_level hx]))
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib]
    have h3 := (sum_shift_le g h2 N).trans (ih (N + 1))
    have h4 := sum_defi_le hd hG u N
    push_cast
    linarith

/-! ### Clean nodes -/

/-- No node at depth less than `n` below `x` misses a child. -/
def Clean (d : ℕ) (G : SimpleGraph V) : ℕ → List V → Prop
  | 0, _ => True
  | n + 1, x => (ch G x).card = d ∧ ∀ c ∈ ch G x, Clean d G n (c :: x)

theorem Clean.mono {n n' : ℕ} (h : n' ≤ n) : ∀ {x : List V}, Clean d G n x → Clean d G n' x := by
  induction n' generalizing n with
  | zero => intro x _; trivial
  | succ n' ih =>
    intro x hx
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨hx.1, fun c hc => ih (by omega) (hx.2 c hc)⟩

theorem Clean.desc {k n : ℕ} : ∀ {x y : List V}, Clean d G (k + n) x → y ∈ desc G k x →
    Clean d G n y := by
  induction k with
  | zero =>
    intro x y hx hy
    simp only [Influence.desc, mem_singleton] at hy
    subst hy; simpa using hx
  | succ k ih =>
    intro x y hx hy
    simp only [Influence.desc, mem_biUnion] at hy
    obtain ⟨c, hc, hy⟩ := hy
    rw [show k + 1 + n = (k + n) + 1 by ring] at hx
    exact ih (hx.2 c hc) hy

theorem clean_of_acc (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (R : ℕ) : ∀ (n : ℕ) (x : List V),
    IsNode G x → 2 ≤ x.length → R ≤ n → acc G (d : ℝ)⁻¹ n (defi d G) x < ((d : ℝ)⁻¹) ^ R →
      Clean d G R x := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < (d : ℝ)⁻¹ := by positivity
  have hb1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  induction R with
  | zero => intros; trivial
  | succ R ih =>
    intro n x hx h2 hn h
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [acc_succ] at h
    have hc : ∀ c ∈ ch G x, 0 ≤ acc G (d : ℝ)⁻¹ n (defi d G) (c :: x) := fun c hc =>
      acc_defi_nonneg hG n (hx.cons hc) (by rw [List.length_cons]; omega)
    have hs := Finset.sum_nonneg hc
    have h3 := defi_nonneg hG hx h2
    refine ⟨?_, fun c hc' => ih n _ (hx.cons hc') (by rw [List.length_cons]; omega) (by omega) ?_⟩
    · have h4 : defi d G x < 1 := by
        have := mul_nonneg hb0.le hs
        have := pow_le_one₀ (n := R + 1) hb0.le hb1
        linarith
      have h5 := card_ch_le hG hx h2
      unfold defi at h4
      have h6 : (d : ℝ) < (ch G x).card + 1 := by linarith
      have h7 : d < (ch G x).card + 1 := by exact_mod_cast h6
      omega
    · have h4 := Finset.single_le_sum hc hc'
      rw [pow_succ'] at h
      refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ h) hb0.le
      have := mul_le_mul_of_nonneg_left h4 hb0.le
      linarith

/-- Below a clean node the tree is regular. -/
theorem card_desc_clean (k : ℕ) : ∀ {x : List V}, Clean d G k x → (desc G k x).card = d ^ k := by
  induction k with
  | zero => intro x _; simp [Influence.desc]
  | succ k ih =>
    intro x hx
    have h := sum_desc_succ (G := G) k x fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have h2 : ∑ c ∈ ch G x, ((Influence.desc G k (c :: x)).card : ℝ) = ∑ _c ∈ ch G x, (d : ℝ) ^ k :=
      Finset.sum_congr rfl fun c hc => by rw [ih (hx.2 c hc)]; push_cast; rfl
    rw [h2, Finset.sum_const, hx.1, nsmul_eq_mul, ← pow_succ'] at h
    exact_mod_cast h

/-- At a node with all its children, every neighbour except the predecessor is a child. -/
theorem mem_ch_of_adj (hG : ∀ v, G.degree v ≤ d + 1) {a p c : V} {l : List V}
    (hx : IsNode G (a :: p :: l)) (hc : (ch G (a :: p :: l)).card = d) (h : G.Adj a c) (hp : c ≠ p) :
    c ∈ ch G (a :: p :: l) := by
  rw [Finset.eq_of_subset_of_card_le (ch_subset_erase (G := G) (l := l))
    ((card_erase_le hG hx).trans hc.ge), Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨hp, h⟩

/-- **Walk back.** A nonbacktracking walk from a clean node avoids the node. -/
theorem walk_back (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) : ∀ (a p : V) (l w : List V),
    IsNode G (a :: p :: l) → Clean d G n (a :: p :: l) → (a :: w).Nodup → (a :: w).IsChain G.Adj →
      w.length ≤ n → w.head? ≠ some p → ∀ v ∈ w, v ∉ a :: p :: l := by
  induction n with
  | zero =>
    intro a p l w _ _ _ _ h _ v hv
    rw [List.length_eq_zero_iff.1 (by omega : w.length = 0)] at hv
    simp at hv
  | succ n ih =>
    intro a p l w hx hcl hnd hch hlen hp v hv
    cases w with
    | nil => simp at hv
    | cons c w =>
      have hcp : c ≠ p := fun h => hp (by simp [h])
      have hc := mem_ch_of_adj hG hx hcl.1 (List.isChain_cons_cons.1 hch).1 hcp
      rcases List.mem_cons.1 hv with rfl | hv
      · exact (mem_ch.1 hc).2
      · have h := ih c a (p :: l) w (hx.cons hc) (hcl.2 c hc) (List.nodup_cons.1 hnd).2
          (List.isChain_cons_cons.1 hch).2 (by simpa using hlen) ?_ v hv
        · exact fun h' => h (List.mem_cons_of_mem _ h')
        · intro h
          have h1 : a ∈ w := List.mem_of_mem_head? h
          exact (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h1)

/-! ### Balls -/

/-- Two vertices are joined by a walk of length at most `n`. -/
def Near (G : SimpleGraph V) (n : ℕ) (a c : V) : Prop := ∃ p : G.Walk a c, p.length ≤ n

theorem Near.refl (n : ℕ) (a : V) : Near G n a a := ⟨.nil, by simp⟩

theorem Near.symm {n : ℕ} {a c : V} (h : Near G n a c) : Near G n c a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem near_of_suffix {c : V} {t : List V} (l : List V) : ∀ (a : V) (n : ℕ),
    (a :: l).IsChain G.Adj → c :: t <:+ a :: l → (a :: l).length ≤ (c :: t).length + n →
      Near G n a c := by
  induction l with
  | nil =>
    intro a n _ h _
    rcases List.suffix_cons_iff.1 h with h | h
    · rw [(List.cons.inj h).1]; exact Near.refl n a
    · simp at h
  | cons a' l ih =>
    intro a n hc h hn
    rcases List.suffix_cons_iff.1 h with h | h
    · rw [(List.cons.inj h).1]; exact Near.refl n a
    · have h1 := h.length_le
      simp only [List.length_cons] at h1 hn
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      obtain ⟨p, hp⟩ := ih a' n (List.isChain_cons_cons.1 hc).2 h (by simp only [List.length_cons]; omega)
      exact ⟨.cons (List.isChain_cons_cons.1 hc).1 p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

theorem card_ball_le (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) : ∀ a : V,
    (univ.filter (Near G n a)).card ≤ (d + 2) ^ n := by
  induction n with
  | zero =>
    intro a
    refine (Finset.card_le_card (t := {a}) fun c hc => ?_).trans (by simp)
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hc).2
    rw [Finset.mem_singleton]
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
  | succ n ih =>
    intro a
    have hsub : univ.filter (Near G (n + 1) a) ⊆
        insert a ((G.neighborFinset a).biUnion fun c => univ.filter (Near G n c)) := by
      intro c hc
      obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hc).2
      cases p with
      | nil => exact Finset.mem_insert_self _ _
      | cons h p =>
        rw [SimpleGraph.Walk.length_cons] at hp
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, by simpa using h,
          Finset.mem_filter.2 ⟨mem_univ _, p, by omega⟩⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have h1 := Finset.card_biUnion_le_card_mul (G.neighborFinset a)
      (fun c => univ.filter (Near G n c)) _ fun c _ => ih c
    have h2 : (G.neighborFinset a).card ≤ d + 1 := (G.card_neighborFinset_eq_degree a).le.trans (hG a)
    have h3 : 1 ≤ (d + 2) ^ n := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ (d + 1) * (d + 2) ^ n + (d + 2) ^ n :=
          add_le_add (h1.trans (Nat.mul_le_mul_right _ h2)) h3
      _ = (d + 2) ^ (n + 1) := by rw [pow_succ]; ring

end CriticalMixing.IsingUpper.Influence
