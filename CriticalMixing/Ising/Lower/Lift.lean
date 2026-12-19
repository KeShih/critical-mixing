import CriticalMixing.Ising.Lower.Worm
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Random lifts of complete and complete bipartite graphs

`Lift s N` is the finite set of families `ρ x y ∈ Perm (Fin N)` with `ρ y x = (ρ x y)⁻¹`. The graph `liftGraph ρ` on
`Fin s × Fin N` joins `(x, i)` to `(y, ρ x y i)` when the corresponding fibres are adjacent in the base graph.

For a fixed edge set `F`, all values of `ρ x y i` that are not matched by `F` are equally likely among the `ρ` with
`F ⊆ E(liftGraph ρ)`. This gives the two counting bounds `count_hit` and `count_close`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

variable {s N : ℕ}

/-- Compatible families of bijections between the fibres. -/
abbrev Lift (s N : ℕ) := {ρ : Fin s → Fin s → Equiv.Perm (Fin N) // ∀ x y, ρ y x = (ρ x y)⁻¹}

instance : Nonempty (Lift s N) := ⟨⟨fun _ _ => 1, fun _ _ => by simp⟩⟩

/-- Use every pair of distinct fibres, or just pairs across the two halves. -/
class LiftBase where
  bipartite : Bool

variable [base : LiftBase]

def side (x : Fin s) : Bool := decide (x.val < s / 2)

def adjacent (x y : Fin s) : Prop :=
  if base.bipartite then side x ≠ side y else x ≠ y

instance (x y : Fin s) : Decidable (adjacent x y) := by
  unfold adjacent
  split <;> infer_instance

lemma adjacent.ne {x y : Fin s} (h : adjacent x y) : x ≠ y := by
  rintro rfl
  simp [adjacent] at h

lemma adjacent.symm {x y : Fin s} (h : adjacent x y) : adjacent y x := by
  unfold adjacent at *
  split at h <;> rename_i h' <;> simp [h', h.symm]

def baseSize (Δ : ℕ) : ℕ := if base.bipartite then 2 * Δ else Δ + 1

lemma baseSize_cases (Δ : ℕ) : baseSize Δ = 2 * Δ ∨ baseSize Δ = Δ + 1 := by
  unfold baseSize
  split <;> simp

lemma base_degree {Δ : ℕ} (hs : s = baseSize Δ) (x : Fin s) :
    #{y : Fin s | adjacent x y} = Δ := by
  by_cases hb : base.bipartite = true
  · have he : s = 2 * Δ := by simpa [baseSize, hb] using hs
    have hhalf : s / 2 = Δ := by omega
    have ht : ∀ y, adjacent x y ↔
        (x.val < Δ ∧ Δ ≤ y.val) ∨ (Δ ≤ x.val ∧ y.val < Δ) := by
      intro y
      simp only [adjacent, hb, ite_true, side, hhalf]
      by_cases h : x.val < Δ <;> by_cases h' : y.val < Δ <;> simp [h, h'] <;> omega
    let f : Fin Δ → Fin s := fun i => ⟨if x.val < Δ then i.val + Δ else i.val, by split <;> omega⟩
    rw [← Fintype.card_fin Δ, ← card_univ]
    refine (card_bij (fun i _ => f i) ?_ ?_ ?_).symm
    · intro i _
      simp only [mem_filter, mem_univ, true_and, ht, f]
      split <;> omega
    · intro i _ j _ h
      apply Fin.ext
      have h' := congrArg Fin.val h
      simp only [f] at h'
      split at h' <;> omega
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, ht] at hy
      refine ⟨⟨if x.val < Δ then y.val - Δ else y.val, by split <;> omega⟩, mem_univ _, Fin.ext ?_⟩
      simp only [f]
      split <;> omega
  · have he : s = Δ + 1 := by simpa [baseSize, hb] using hs
    have hf : (univ.filter fun y : Fin s => adjacent x y) = univ.erase x := by
      ext y
      simp [adjacent, hb, ne_comm]
    rw [hf, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, he, Nat.add_sub_cancel]

/-- Lift the chosen regular base using the matchings in `ρ`. -/
def liftGraph (ρ : Lift s N) : SimpleGraph (Fin s × Fin N) where
  Adj p q := adjacent p.1 q.1 ∧ ρ.1 p.1 q.1 p.2 = q.2
  symm := ⟨fun p q h => ⟨h.1.symm, by rw [ρ.2 p.1 q.1, ← h.2]; simp⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (ρ : Lift s N) : DecidableRel (liftGraph ρ).Adj := fun p q =>
  inferInstanceAs (Decidable (adjacent p.1 q.1 ∧ ρ.1 p.1 q.1 p.2 = q.2))

lemma liftGraph_adj (ρ : Lift s N) (p q : Fin s × Fin N) :
    (liftGraph ρ).Adj p q ↔ adjacent p.1 q.1 ∧ ρ.1 p.1 q.1 p.2 = q.2 := Iff.rfl

theorem liftGraph_degree {Δ : ℕ} (hs : s = baseSize Δ) (ρ : Lift s N) (p : Fin s × Fin N) :
    (liftGraph ρ).degree p = Δ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← base_degree hs p.1]
  symm
  refine card_bij (fun y _ => (y, ρ.1 p.1 y p.2)) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset, liftGraph_adj]
    exact ⟨(mem_filter.1 hy).2, rfl⟩
  · intro a _ b _ h
    exact (Prod.ext_iff.1 h).1
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset, liftGraph_adj] at hq
    exact ⟨q.1, mem_filter.2 ⟨mem_univ _, hq.1⟩, Prod.ext rfl hq.2⟩

/-- Compose the matching between the fibres `x` and `y` with `g` on the side of `y`. -/
def twist {x y : Fin s} (hxy : x ≠ y) (g : Equiv.Perm (Fin N)) (ρ : Lift s N) : Lift s N :=
  ⟨fun a b => if a = x ∧ b = y then g * ρ.1 x y else if a = y ∧ b = x then ρ.1 y x * g⁻¹ else ρ.1 a b, by
    intro a b
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hxy, hxy.symm, ρ.2 a b]
    · by_cases h2 : a = y ∧ b = x
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hxy, hxy.symm, ρ.2 b a]
      · have h3 : ¬ (b = x ∧ a = y) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
        beta_reduce
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ρ.2 a b]⟩

lemma twist_apply {x y : Fin s} (hxy : x ≠ y) (g : Equiv.Perm (Fin N)) (ρ : Lift s N) :
    (twist hxy g ρ).1 x y = g * ρ.1 x y := by simp [twist]

lemma twist_injective {x y : Fin s} (hxy : x ≠ y) (g : Equiv.Perm (Fin N)) :
    Function.Injective (twist (N := N) hxy g) := by
  intro ρ ρ' h
  have h' : ∀ a b, (twist hxy g ρ).1 a b = (twist hxy g ρ').1 a b := fun a b => by rw [h]
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  by_cases h1 : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h1
    simpa [twist_apply] using h' a b
  · by_cases h2 : a = y ∧ b = x
    · obtain ⟨rfl, rfl⟩ := h2
      have := h' b a
      rw [twist_apply, twist_apply] at this
      rw [ρ.2 b a, ρ'.2 b a, mul_left_cancel this]
    · simpa [twist, h1, h2] using h' a b

/-- The vertex `(y, j)` is not matched by `F` to the fibre `x`. -/
def Free (F : Finset (Sym2 (Fin s × Fin N))) (x y : Fin s) (j : Fin N) : Prop :=
  ∀ k, s((x, k), (y, j)) ∉ F

instance (F : Finset (Sym2 (Fin s × Fin N))) (x y : Fin s) : DecidablePred (Free F x y) :=
  fun _ => Fintype.decidableForallFintype

lemma subset_edges_iff (ρ : Lift s N) (F : Finset (Sym2 (Fin s × Fin N))) :
    F ⊆ (liftGraph ρ).edgeFinset ↔ ∀ p q, s(p, q) ∈ F → adjacent p.1 q.1 ∧ ρ.1 p.1 q.1 p.2 = q.2 := by
  constructor
  · intro h p q hpq
    exact SimpleGraph.mem_edgeSet _ |>.1 (SimpleGraph.mem_edgeFinset.1 (h hpq))
  · intro h e he
    induction e with
    | _ p q => exact SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet _).2 (h p q he))

lemma twist_swap_subset {x y : Fin s} (hxy : x ≠ y) {F : Finset (Sym2 (Fin s × Fin N))} {j j' : Fin N}
    (hj : Free F x y j) (hj' : Free F x y j') {ρ : Lift s N} (h : F ⊆ (liftGraph ρ).edgeFinset) :
    F ⊆ (liftGraph (twist hxy (Equiv.swap j j') ρ)).edgeFinset := by
  rw [subset_edges_iff] at h ⊢
  have key : ∀ k l, s((x, k), (y, l)) ∈ F → l ≠ j ∧ l ≠ j' := fun k l hkl =>
    ⟨fun h => hj k (h ▸ hkl), fun h => hj' k (h ▸ hkl)⟩
  rintro ⟨a, k⟩ ⟨b, l⟩ hpq
  obtain ⟨hab, hl⟩ := h _ _ hpq
  refine ⟨hab, ?_⟩
  simp only at hab hl ⊢
  by_cases h1 : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h1
    rw [twist_apply, Equiv.Perm.mul_apply, hl]
    obtain ⟨h1, h2⟩ := key _ _ hpq
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  · by_cases h2 : a = y ∧ b = x
    · obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨h3, h4⟩ := key l k (by rwa [Sym2.eq_swap])
      simp [twist, hab.ne, Equiv.swap_apply_of_ne_of_ne h3 h4, hl]
    · simpa [twist, h1, h2] using hl

/-- The number of lifts whose graph contains `F`. -/
def tot (F : Finset (Sym2 (Fin s × Fin N))) : ℕ := #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset}

/-- The number of those lifts in which `(x, i)` is matched to `(y, j)`. -/
def cnt (F : Finset (Sym2 (Fin s × Fin N))) (x y : Fin s) (i j : Fin N) : ℕ :=
  #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ ρ.1 x y i = j}

lemma sum_cnt (F : Finset (Sym2 (Fin s × Fin N))) (x y : Fin s) (i : Fin N) :
    ∑ j, cnt F x y i j = tot F := by
  unfold cnt tot
  rw [card_eq_sum_card_fiberwise (f := fun ρ : Lift s N => ρ.1 x y i) (t := univ) (by simp)]
  simp only [filter_filter]

lemma cnt_le_of_free {x y : Fin s} (hxy : x ≠ y) {F : Finset (Sym2 (Fin s × Fin N))} {j j' : Fin N}
    (hj : Free F x y j) (hj' : Free F x y j') (i : Fin N) : cnt F x y i j ≤ cnt F x y i j' := by
  refine card_le_card_of_injOn (twist hxy (Equiv.swap j j')) ?_ (twist_injective hxy _).injOn
  intro ρ hρ
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hρ ⊢
  refine ⟨twist_swap_subset hxy hj hj' hρ.1, ?_⟩
  rw [twist_apply, Equiv.Perm.mul_apply, hρ.2, Equiv.swap_apply_left]

lemma cnt_eq_zero {x y : Fin s} {F : Finset (Sym2 (Fin s × Fin N))} {i j : Fin N}
    (hi : ∀ j, s((x, i), (y, j)) ∉ F) (hj : ¬ Free F x y j) : cnt F x y i j = 0 := by
  unfold Free at hj
  push Not at hj
  obtain ⟨k, hk⟩ := hj
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ _ h => ?_)
  have h1 := ((subset_edges_iff ρ F).1 h.1 _ _ hk).2
  have h2 : k = i := (ρ.1 x y).injective (h1.trans h.2.symm)
  exact hi j (h2 ▸ hk)

/-- If `(x, i)` is unmatched, its partner falls in `S` with probability at most `|S| / N`, for every `S` that
contains all matched vertices. -/
lemma sum_cnt_le {x y : Fin s} (hxy : x ≠ y) {F : Finset (Sym2 (Fin s × Fin N))} {i : Fin N}
    (hi : ∀ j, s((x, i), (y, j)) ∉ F) (S : Finset (Fin N)) (hS : ∀ j, j ∉ S → Free F x y j) :
    N * ∑ j ∈ S, cnt F x y i j ≤ #S * tot F := by
  rw [← sum_cnt F x y i]
  by_cases h : ∃ j₀, Free F x y j₀
  · obtain ⟨j₀, h₀⟩ := h
    have hc : ∀ j, cnt F x y i j = if Free F x y j then cnt F x y i j₀ else 0 := by
      intro j
      split_ifs with hj
      · exact le_antisymm (cnt_le_of_free hxy hj h₀ i) (cnt_le_of_free hxy h₀ hj i)
      · exact cnt_eq_zero hi hj
    generalize cnt F x y i j₀ = c at hc
    simp_rw [hc]
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : #S + #{j | Free F x y j} = N + #{j ∈ S | Free F x y j} := by
      have : S ∪ ({j | Free F x y j} : Finset (Fin N)) = univ := by
        ext j
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, hS j hj]
      have h2 := card_union_add_card_inter S ({j | Free F x y j} : Finset (Fin N))
      rw [this, card_univ, Fintype.card_fin, ← filter_mem_eq_inter] at h2
      simp only [mem_filter, mem_univ, true_and] at h2
      exact h2.symm
    have h2 : #S ≤ N := by simpa using card_le_univ S
    have h3 : #{j | Free F x y j} ≤ N := by simpa using card_le_univ ({j | Free F x y j} : Finset (Fin N))
    generalize #S = a at *
    generalize #{j | Free F x y j} = b at *
    generalize #{j ∈ S | Free F x y j} = d at *
    have h4 : N * d ≤ a * b := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h2
      have : d + a' = b := by omega
      subst this
      nlinarith
    calc N * (d * c) = N * d * c := by ring
      _ ≤ a * b * c := Nat.mul_le_mul_right _ h4
      _ = a * (b * c) := by ring
  · push Not at h
    rw [sum_eq_zero fun j _ => cnt_eq_zero hi (h j)]
    simp

/-- The edges of `F` between two fibres, named by the pair `c` of fibres. -/
def cls (F : Finset (Sym2 (Fin s × Fin N))) (c : Sym2 (Fin s)) : Finset (Sym2 (Fin s × Fin N)) :=
  {e ∈ F | Sym2.map Prod.fst e = c}

lemma card_not_free_le {x y : Fin s} (hxy : x ≠ y) (F : Finset (Sym2 (Fin s × Fin N))) :
    #{j | ¬ Free F x y j} ≤ #(cls F s(x, y)) := by
  classical
  let f : Fin N → Sym2 (Fin s × Fin N) := fun j =>
    if h : ∃ k, s((x, k), (y, j)) ∈ F then s((x, h.choose), (y, j)) else s((x, j), (y, j))
  refine card_le_card_of_injOn f ?_ ?_
  · intro j hj
    have hj' : ∃ k, s((x, k), (y, j)) ∈ F := by
      simpa [Free] using hj
    simp only [f, dite_eq_left hj', cls, coe_filter, Set.mem_ofPred_eq]
    exact ⟨hj'.choose_spec, rfl⟩
  · have hf : ∀ j, ∃ k, f j = s((x, k), (y, j)) := by
      intro j
      by_cases h : ∃ k, s((x, k), (y, j)) ∈ F
      · exact ⟨h.choose, by simp only [f, dite_eq_left h]⟩
      · exact ⟨j, by simp only [f, dite_eq_right h]⟩
    intro j _ j' _ h
    obtain ⟨k, hk⟩ := hf j
    obtain ⟨k', hk'⟩ := hf j'
    rw [hk, hk', Sym2.eq_iff] at h
    rcases h with h | h
    · exact (Prod.ext_iff.1 h.2).2
    · exact absurd (Prod.ext_iff.1 h.1).1 hxy

/-- **Closing.** A prescribed partner has probability at most `10 / N` unless `F` nearly exhausts the matching. -/
theorem count_close {F : Finset (Sym2 (Fin s × Fin N))} {v w : Fin s × Fin N} (hvw : v.1 ≠ w.1)
    (he : s(v, w) ∉ F) (hgood : N ≤ 10 * (N - #(cls F s(v.1, w.1)))) :
    N * #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj v w} ≤ 10 * tot F := by
  obtain ⟨x, i⟩ := v
  obtain ⟨y, j⟩ := w
  simp only at hvw hgood
  by_cases hbase : adjacent x y
  swap
  · simp [liftGraph_adj, hbase]
  have h0 : #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj (x, i) (y, j)}
      = cnt F x y i j := by
    unfold cnt
    congr 1
    ext ρ
    simp [liftGraph_adj, hbase]
  rw [h0]
  by_cases hi : ∀ j', s((x, i), (y, j')) ∉ F
  · by_cases hj : Free F x y j
    · have h1 : #{j | Free F x y j} * cnt F x y i j ≤ tot F := by
        rw [← sum_cnt F x y i, ← smul_eq_mul, ← sum_const]
        refine (sum_le_sum fun j' hj' => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
        exact cnt_le_of_free hvw hj (by simpa using hj') i
      have h2 : N ≤ 10 * #{j | Free F x y j} := by
        have h3 := card_not_free_le hvw F
        have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun j => Free F x y j)
        rw [card_univ, Fintype.card_fin] at h4
        omega
      calc N * cnt F x y i j ≤ 10 * #{j | Free F x y j} * cnt F x y i j := Nat.mul_le_mul_right _ h2
        _ = 10 * (#{j | Free F x y j} * cnt F x y i j) := by ring
        _ ≤ 10 * tot F := Nat.mul_le_mul_left _ h1
    · rw [cnt_eq_zero hi hj]; simp
  · push Not at hi
    obtain ⟨j', hj'⟩ := hi
    have : cnt F x y i j = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ _ h => he ?_)
      have h1 : ρ.1 x y i = j' := ((subset_edges_iff ρ F).1 h.1 _ _ hj').2
      rwa [← h.2, h1]
    rw [this]; simp

/-- **Intersections.** A free edge at `w` ends at a vertex met by `F` with probability at most
`|V(F)| / N`, summed over the fibres. -/
theorem count_hit (F : Finset (Sym2 (Fin s × Fin N))) (w : Fin s × Fin N) :
    N * ∑ v, #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧
        ((liftGraph ρ).Adj v w ∧ s(v, w) ∉ F) ∧ 1 ≤ deg F v}
      ≤ #{z | 1 ≤ deg F z} * tot F := by
  obtain ⟨x, i⟩ := w
  have hR : #{z : Fin s × Fin N | 1 ≤ deg F z} = ∑ y, #{j | 1 ≤ deg F (y, j)} := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type]
  rw [hR, Fintype.sum_prod_type, mul_sum, sum_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    rw [sum_eq_zero fun j _ => card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ _ h => h.2.1.1.1.ne rfl)]
    simp
  by_cases hi : ∀ j, s((x, i), (y, j)) ∉ F
  · refine le_trans (Nat.mul_le_mul_left _ ?_) (sum_cnt_le hxy hi {j | 1 ≤ deg F (y, j)} ?_)
    · rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      split_ifs with hj
      · refine card_le_card fun ρ hρ => ?_
        simp only [mem_filter, mem_univ, true_and] at hρ ⊢
        exact ⟨hρ.1, hρ.2.1.1.symm.2⟩
      · simp [hj]
    · intro j hj k hk
      refine hj ?_
      rw [mem_filter]
      refine ⟨mem_univ _, card_pos.2 ⟨_, mem_filter.2 ⟨hk, by simp⟩⟩⟩
  · push Not at hi
    obtain ⟨j', hj'⟩ := hi
    rw [sum_eq_zero]
    · simp
    · intro j _
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ρ _ h => h.2.1.2 ?_)
      have h1 : ρ.1 x y i = j' := ((subset_edges_iff ρ F).1 h.1 _ _ hj').2
      have h2 : ρ.1 x y i = j := h.2.1.1.symm.2
      rwa [Sym2.eq_swap, ← h2, h1]

end CriticalMixing.IsingLower
