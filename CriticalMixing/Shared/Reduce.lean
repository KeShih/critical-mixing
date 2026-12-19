import CriticalMixing.Shared.Average
import CriticalMixing.Shared.Counting
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# From meeting probabilities to the first moment

* `PathCtx` collects what the meeting bound needs from a simple path.
* `moment_of_prob`: if every path with `j ≥ 2` edges has probability at least `κ / d ^ j` at each of
  its `j - 1` meeting indices, then the first moment is at most `4 / κ + 1 / d`.
* `exists_large`: adding isolated vertices makes room for the dummy slots.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} {G : SimpleGraph V} {d : ℕ}

/-- The function `c` runs through a simple path with `j` edges and repeats its last vertex. -/
structure PathCtx (G : SimpleGraph V) (c : ℕ → V) (j : ℕ) : Prop where
  inj : ∀ a ≤ j, ∀ b ≤ j, c a = c b → a = b
  adj : ∀ i < j, G.Adj (c i) (c (i + 1))
  stop : c (j + 1) = c j

/-- The vertex from which a walk towards index `p` arrives at index `i`. -/
def arr (c : ℕ → V) (p i : ℕ) : V := if i < p then c (i - 1) else c (i + 1)

/-- The vertex to which a walk towards index `p` goes from index `i`. -/
def tgt (c : ℕ → V) (p i : ℕ) : V := if i < p then c (i + 1) else c (i - 1)

lemma loc_iff {c : ℕ → V} {p i : ℕ} (h : i ≠ p) (t : V → V) :
    Loc c p i t ↔ t (arr c p i) = tgt c p i := by
  by_cases hi : i < p <;> simp [Loc, arr, tgt, hi, h]

lemma loc_self {c : ℕ → V} {p : ℕ} (t : V → V) :
    Loc c p p t ↔ t (c (p - 1)) = t (c (p + 1)) := by
  simp [Loc]

namespace PathCtx

variable {c : ℕ → V} {j p i : ℕ}

lemma adj_tgt (h : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) (hi : i ≤ j) (_hip : i ≠ p) :
    G.Adj (c i) (tgt c p i) := by
  unfold tgt
  split_ifs with hlt
  · exact h.adj i (by omega)
  · have := h.adj (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm

lemma arr_end (h : PathCtx G c j) (hp : 1 ≤ p) (hpj : p < j) (hi : i = 0 ∨ i = j) :
    arr c p i = c i := by
  unfold arr
  rcases hi with rfl | rfl
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), h.stop]

lemma adj_arr (h : PathCtx G c j) (hi : i ≤ j) (_hip : i ≠ p) (h0 : i ≠ 0)
    (hj : i ≠ j) : G.Adj (c i) (arr c p i) := by
  unfold arr
  split_ifs with hlt
  · have := h.adj (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this.symm
  · exact h.adj i (by omega)

lemma arr_ne_tgt (h : PathCtx G c j) (hpj : p < j) (hi : i ≤ j) (_hip : i ≠ p) (_h0 : i ≠ 0)
    (hj : i ≠ j) : arr c p i ≠ tgt c p i := by
  unfold arr tgt
  split_ifs with hlt
  · intro e
    have := h.inj _ (by omega) _ (by omega) e
    omega
  · intro e
    have := h.inj _ (by omega) _ (by omega) e
    omega

end PathCtx

section

variable [Fintype V]

lemma joins_of_mem {x z : V} {j : ℕ} {l : List V} (h : l ∈ simplePaths G x z j) :
    Joins x z l := by
  obtain ⟨h1, -, h3, h4, -⟩ := mem_simplePaths.1 h
  exact ⟨h1, h3, h4⟩

lemma pathCtx_of_mem {x z : V} {j : ℕ} {l : List V} (h : l ∈ simplePaths G x z j) :
    PathCtx G (pathFun z l) j := by
  have hJ := joins_of_mem h
  obtain ⟨-, h2, -, -, h5⟩ := mem_simplePaths.1 h
  refine ⟨fun a ha b hb e => hJ.inj (by omega) (by omega) e, fun i hi => ?_, ?_⟩
  · rw [Joins.pathFun_eq z l (by omega), Joins.pathFun_eq z l (by omega)]
    exact List.isChain_iff_getElem.1 h2 i (by omega)
  · have := hJ.end_eq
    rw [h5, Nat.add_sub_cancel] at this
    rw [this, Joins.beyond z l (by omega)]

lemma card_simplePaths_one_le (x z : V) : (simplePaths G x z 1).card ≤ 1 := by
  refine (Finset.card_le_card (t := {[x, z]}) ?_).trans (by simp)
  intro l hl
  obtain ⟨-, -, h3, h4, h5⟩ := mem_simplePaths.1 hl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h5
  simp at h3 h4
  simp [h3, h4]

/-- A lower bound for the meeting probabilities bounds the first moment. -/
lemma moment_of_prob (hd : 1 ≤ d) (x z : V) (Q : List V → Prop) (pr : List V → ℕ → ℝ) {κ : ℝ}
    (hκ : 0 < κ)
    (h2 : ∀ P : Finset (List V), (∀ l ∈ P, Joins x z l) →
      ∑ l ∈ P, ∑ p ∈ Ico 1 (l.length - 1), pr l p ≤ 2)
    (hpr : ∀ j, ∀ l ∈ simplePaths G x z j, Q l → ∀ p, 1 ≤ p → p < j → κ / (d : ℝ) ^ j ≤ pr l p)
    (M : ℕ) :
    ∑ j ∈ range M, (j : ℝ) * ((simplePaths G x z j).filter Q).card / (d : ℝ) ^ j ≤
      4 / κ + 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set n : ℕ → ℝ := fun j => (((simplePaths G x z j).filter Q).card : ℝ) with hn
  have hn0 : ∀ j, 0 ≤ n j := fun j => Nat.cast_nonneg _
  have hdisj : Set.PairwiseDisjoint (↑(range M) : Set ℕ)
      (fun j => (simplePaths G x z j).filter Q) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 fun l h1 h2 => hab ?_
    have e1 := (mem_simplePaths.1 (Finset.mem_filter.1 h1).1).2.2.2.2
    have e2 := (mem_simplePaths.1 (Finset.mem_filter.1 h2).1).2.2.2.2
    omega
  -- the bound of two meetings, with `j - 1` meeting indices for each path
  have hmain : ∑ j ∈ range M, ((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j) ≤ 2 := by
    refine le_trans ?_ (h2 ((range M).biUnion fun j => (simplePaths G x z j).filter Q) ?_)
    · rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j)
          = ∑ l ∈ (simplePaths G x z j).filter Q, ((j - 1 : ℕ) : ℝ) * (κ / (d : ℝ) ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun l hl => ?_
            obtain ⟨hl, hQ⟩ := Finset.mem_filter.1 hl
            have h5 := (mem_simplePaths.1 hl).2.2.2.2
            rw [h5, Nat.add_sub_cancel]
            calc ((j - 1 : ℕ) : ℝ) * (κ / (d : ℝ) ^ j) = ∑ _p ∈ Ico 1 j, κ / (d : ℝ) ^ j := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum fun p hp =>
                  hpr j l hl hQ p (Finset.mem_Ico.1 hp).1 (Finset.mem_Ico.1 hp).2
    · intro l hl
      obtain ⟨j, -, hl⟩ := Finset.mem_biUnion.1 hl
      exact joins_of_mem (Finset.mem_filter.1 hl).1
  -- paths with one edge
  have hone : n 1 ≤ 1 := by
    have := (Finset.card_filter_le (simplePaths G x z 1) Q).trans (card_simplePaths_one_le x z)
    simp only [hn]
    exact_mod_cast this
  have hterm : ∀ j : ℕ, (j : ℝ) * n j / (d : ℝ) ^ j ≤
      2 / κ * (((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j)) + if j = 1 then 1 / (d : ℝ) else 0 := by
    intro j
    have e : 2 / κ * (((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j)) =
        (2 * ((j - 1 : ℕ) : ℝ)) * n j / (d : ℝ) ^ j := by
      field_simp
    rw [e]
    rcases Nat.lt_trichotomy j 1 with h | rfl | h
    · obtain rfl : j = 0 := by omega
      simp
    · simp only [Nat.cast_one, one_mul, pow_one, ite_true, Nat.sub_self, Nat.cast_zero, mul_zero,
        zero_mul, zero_div, zero_add]
      exact div_le_div_of_nonneg_right hone hd'.le
    · rw [ite_eq_right (by omega), add_zero]
      have : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by
        have : j ≤ 2 * (j - 1) := by omega
        exact_mod_cast this
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (hn0 j)) (by positivity)
  calc ∑ j ∈ range M, (j : ℝ) * n j / (d : ℝ) ^ j
      ≤ ∑ j ∈ range M, (2 / κ * (((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j)) +
          if j = 1 then 1 / (d : ℝ) else 0) := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 / κ * (∑ j ∈ range M, ((j - 1 : ℕ) : ℝ) * n j * (κ / (d : ℝ) ^ j)) +
          ∑ j ∈ range M, if j = 1 then 1 / (d : ℝ) else 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 / κ * 2 + 1 / d := by
        refine add_le_add (mul_le_mul_of_nonneg_left hmain (by positivity)) ?_
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity
    _ = 4 / κ + 1 / d := by ring

/-- The slots of a vertex: its neighbors and dummies, `d + 1` in total. -/
lemma exists_slots (hV : d + 2 ≤ Fintype.card V) (hG : ∀ v, G.degree v ≤ d + 1) :
    ∃ S : V → Finset V, ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1 := by
  have h : ∀ v, ∃ s : Finset V, G.neighborFinset v ⊆ s ∧ v ∉ s ∧ s.card = d + 1 := by
    intro v
    obtain ⟨s, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
      (s := G.neighborFinset v) (t := univ.erase v) (n := d + 1)
      (fun u hu => Finset.mem_erase.2
        ⟨fun e => G.loopless.irrefl v (e ▸ (G.mem_neighborFinset v u).1 hu), mem_univ _⟩)
      ((G.card_neighborFinset_eq_degree v).le.trans (hG v))
      (by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]; omega)
    exact ⟨s, h1, fun hv => (Finset.mem_erase.1 (h2 hv)).1 rfl, h3⟩
  choose S hS using h
  exact ⟨S, hS⟩

/-- Isolated vertices can be added without changing the paths or the degree bound. -/
lemma exists_large (G : SimpleGraph V) (d : ℕ) (hG : ∀ v, G.degree v ≤ d + 1) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (f : V → W), Function.Injective f ∧
      (∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) ∧ (∀ w, H.degree w ≤ d + 1) ∧
      d + 2 ≤ Fintype.card W ∧ Fintype.card V ≤ Fintype.card W := by
  let f : V ↪ V ⊕ Fin (d + 2) := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨V ⊕ Fin (d + 2), inferInstance, G.map f, f, f.injective, fun a b => ?_, fun w => ?_,
    by simp [Fintype.card_sum], by simp [Fintype.card_sum]⟩
  · exact SimpleGraph.map_adj_apply
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases w with v | i
    · refine (Finset.card_le_card (t := (G.neighborFinset v).image f) ?_).trans
        (Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree v).le.trans (hG v)))
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hu
      obtain ⟨a, b, hab, ha, rfl⟩ := hu
      obtain rfl : a = v := Sum.inl_injective ha
      exact Finset.mem_image_of_mem _ (by simpa using hab)
    · rw [Finset.card_eq_zero.2]
      · omega
      · refine Finset.eq_empty_iff_forall_notMem.2 fun u hu => ?_
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hu
        obtain ⟨a, b, -, ha, -⟩ := hu
        exact Sum.inl_ne_inr ha

end

/-- An embedding as an induced subgraph does not decrease the number of simple paths. -/
lemma card_simplePaths_le_of_embedding [Fintype V] {W : Type} [Fintype W] {H : SimpleGraph W}
    {f : V → W}
    (hf : Function.Injective f) (hadj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) (x z : V) (j : ℕ)
    {Q : List V → Prop} {Q' : List W → Prop} (hQ : ∀ l, Q l → Q' (l.map f)) :
    ((simplePaths G x z j).filter Q).card ≤ ((simplePaths H (f x) (f z) j).filter Q').card := by
  refine Finset.card_le_card_of_injOn (List.map f) ?_ (hf.list_map.injOn)
  intro l hl
  obtain ⟨hl, hq⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_simplePaths.1 hl
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_simplePaths.2 ⟨h1.map hf, ?_, ?_, ?_, ?_⟩, hQ l hq⟩)
  · rw [List.isChain_map]
    exact h2.imp fun a b hab => (hadj a b).2 hab
  · rw [List.head?_map, h3]; rfl
  · rw [List.getLast?_map, h4]; rfl
  · rw [List.length_map, h5]

end CriticalMixing.Shared
