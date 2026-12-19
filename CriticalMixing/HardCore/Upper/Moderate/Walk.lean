import CriticalMixing.HardCore.Upper.Interfaces
import CriticalMixing.Shared.Counting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Static walks with fixed orders

A walk from the query `Q` is the list of its labels after `Q.2`. `SW n Q` is the set of the walks with
`n` steps, `run Q p` is the query at the end of `p`, and `pavg n Q φ` is the sum of `φ` over the walks
with weight `d ^ (-n)`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}

/-- The child of `Q` at `u` for the fixed orders. -/
def ch (G : SimpleGraph V) (ρ₀ : V → Ord V) (Q : St V) (u : V) : St V := child G (ρ₀ Q.2) Q u

/-- The neighbours whose queries are not deleted in the static graph. -/
def slots (G : SimpleGraph V) (ρ₀ : V → Ord V) (Q : St V) : Finset V :=
  (G.neighborFinset Q.2).filter fun u => u ∉ (ch G ρ₀ Q u).1

/-- The query after a list of labels. -/
def run (G : SimpleGraph V) (ρ₀ : V → Ord V) : St V → List V → St V
  | Q, [] => Q
  | Q, u :: p => run G ρ₀ (ch G ρ₀ Q u) p

/-- The walks with `n` steps. -/
def SW (G : SimpleGraph V) (ρ₀ : V → Ord V) : ℕ → St V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, Q => (slots G ρ₀ Q).biUnion fun u => (SW G ρ₀ n (ch G ρ₀ Q u)).image (List.cons u)

/-- The weighted sum over the walks with `n` steps. -/
def pavg (G : SimpleGraph V) (ρ₀ : V → Ord V) (d n : ℕ) (Q : St V) (φ : List V → ℝ) : ℝ :=
  (∑ p ∈ SW G ρ₀ n Q, φ p) / (d : ℝ) ^ n

/-! ## One step -/

@[simp] lemma ch_snd (Q : St V) (u : V) : (ch G ρ₀ Q u).2 = u := rfl

lemma mem_ch_fst {Q : St V} {u v : V} :
    v ∈ (ch G ρ₀ Q u).1 ↔ v ∈ Q.1 ∨ v = Q.2 ∨ (G.Adj Q.2 v ∧ ρ₀ Q.2 v < ρ₀ Q.2 u) := by
  simp [ch, child, or_left_comm]

lemma subset_ch (Q : St V) (u : V) : Q.1 ⊆ (ch G ρ₀ Q u).1 := fun _ h => mem_ch_fst.2 (Or.inl h)

lemma snd_mem_ch (Q : St V) (u : V) : Q.2 ∈ (ch G ρ₀ Q u).1 := mem_ch_fst.2 (Or.inr (Or.inl rfl))

lemma mem_slots {Q : St V} {u : V} : u ∈ slots G ρ₀ Q ↔ G.Adj Q.2 u ∧ u ∉ Q.1 := by
  simp only [slots, mem_filter, SimpleGraph.mem_neighborFinset, mem_ch_fst, not_or, lt_self_iff_false,
    and_false, not_false_iff, and_true]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.ne'⟩⟩

lemma nontop_ch {Q : St V} {u : V} (h : G.Adj Q.2 u) : Nontop G (ch G ρ₀ Q u) :=
  ⟨Q.2, snd_mem_ch Q u, h.symm⟩

lemma nontop_of_mem {Q : St V} {u : V} (h : u ∈ slots G ρ₀ Q) : Nontop G (ch G ρ₀ Q u) :=
  nontop_ch (mem_slots.1 h).1

lemma card_slots_le (hG : ∀ v, G.degree v ≤ d + 1) {Q : St V} (hQ : Nontop G Q) :
    (slots G ρ₀ Q).card ≤ d := by
  obtain ⟨w, hw, hadj⟩ := hQ
  have h1 : slots G ρ₀ Q ⊆ (G.neighborFinset Q.2).erase w := fun u hu => by
    rw [mem_slots] at hu
    refine Finset.mem_erase.2 ⟨fun h => hu.2 (h ▸ hw), by simpa using hu.1⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (by simpa using hadj), G.card_neighborFinset_eq_degree] at h2
  have := hG Q.2
  omega

/-! ## Sums over walks -/

lemma sum_SW_succ (n : ℕ) (Q : St V) (φ : List V → ℝ) :
    ∑ p ∈ SW G ρ₀ (n + 1) Q, φ p =
      ∑ u ∈ slots G ρ₀ Q, ∑ p ∈ SW G ρ₀ n (ch G ρ₀ Q u), φ (u :: p) := by
  rw [SW, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image fun _ _ _ _ h => (List.cons.inj h).2]
  · intro u _ v _ huv
    refine Finset.disjoint_left.2 fun l h1 h2 => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨q, -, h⟩ := Finset.mem_image.1 h2
    exact huv (List.cons.inj h).1.symm

lemma pavg_zero (Q : St V) (φ : List V → ℝ) : pavg G ρ₀ d 0 Q φ = φ [] := by simp [pavg, SW]

lemma pavg_succ (n : ℕ) (Q : St V) (φ : List V → ℝ) :
    pavg G ρ₀ d (n + 1) Q φ =
      (∑ u ∈ slots G ρ₀ Q, pavg G ρ₀ d n (ch G ρ₀ Q u) fun p => φ (u :: p)) / d := by
  simp only [pavg, sum_SW_succ, ← Finset.sum_div, pow_succ, div_div]

lemma length_of_mem {n : ℕ} {Q : St V} {p : List V} (h : p ∈ SW G ρ₀ n Q) : p.length = n := by
  induction n generalizing Q p with
  | zero => simp only [SW, mem_singleton] at h; simp [h]
  | succ n ih =>
    simp only [SW, mem_biUnion, mem_image] at h
    obtain ⟨u, -, q, hq, rfl⟩ := h
    simp [ih hq]

lemma pavg_mono {n : ℕ} {Q : St V} {φ ψ : List V → ℝ} (h : ∀ p ∈ SW G ρ₀ n Q, φ p ≤ ψ p) :
    pavg G ρ₀ d n Q φ ≤ pavg G ρ₀ d n Q ψ := by
  unfold pavg
  have := Finset.sum_le_sum h
  gcongr

lemma pavg_congr {n : ℕ} {Q : St V} {φ ψ : List V → ℝ} (h : ∀ p ∈ SW G ρ₀ n Q, φ p = ψ p) :
    pavg G ρ₀ d n Q φ = pavg G ρ₀ d n Q ψ := by
  unfold pavg; rw [Finset.sum_congr rfl h]

lemma pavg_nonneg {n : ℕ} {Q : St V} {φ : List V → ℝ} (h : ∀ p ∈ SW G ρ₀ n Q, 0 ≤ φ p) :
    0 ≤ pavg G ρ₀ d n Q φ := div_nonneg (Finset.sum_nonneg h) (by positivity)

lemma pavg_sum {ι : Type*} (s : Finset ι) (n : ℕ) (Q : St V) (φ : ι → List V → ℝ) :
    pavg G ρ₀ d n Q (fun p => ∑ i ∈ s, φ i p) = ∑ i ∈ s, pavg G ρ₀ d n Q (φ i) := by
  simp only [pavg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma pavg_mul (c : ℝ) (n : ℕ) (Q : St V) (φ : List V → ℝ) :
    pavg G ρ₀ d n Q (fun p => c * φ p) = c * pavg G ρ₀ d n Q φ := by
  simp only [pavg, ← Finset.mul_sum, mul_div_assoc]

lemma pavg_const_le (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) {Q : St V} (hQ : Nontop G Q) {c : ℝ}
    (hc : 0 ≤ c) : pavg G ρ₀ d n Q (fun _ => c) ≤ c := by
  induction n generalizing Q with
  | zero => rw [pavg_zero]
  | succ n ih =>
    rw [pavg_succ]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0, hc]
    have hd : (0 : ℝ) < d := by exact_mod_cast h0
    rw [div_le_iff₀ hd]
    calc _ ≤ ∑ _u ∈ slots G ρ₀ Q, c := Finset.sum_le_sum fun u hu => ih (nontop_of_mem hu)
      _ = (slots G ρ₀ Q).card * c := by simp
      _ ≤ d * c := by
          have : ((slots G ρ₀ Q).card : ℝ) ≤ d := by exact_mod_cast card_slots_le hG hQ
          gcongr
      _ = c * d := mul_comm _ _

lemma pavg_le_of_le (hG : ∀ v, G.degree v ≤ d + 1) {n : ℕ} {Q : St V} (hQ : Nontop G Q)
    {φ : List V → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ p ∈ SW G ρ₀ n Q, φ p ≤ c) :
    pavg G ρ₀ d n Q φ ≤ c := (pavg_mono h).trans (pavg_const_le hG n hQ hc)

/-- A function of the first `i` steps. -/
lemma pavg_take (hG : ∀ v, G.degree v ≤ d + 1) {n i : ℕ} (hi : i ≤ n) {Q : St V}
    (hQ : Nontop G Q) {φ : List V → ℝ} (hφ : ∀ p, 0 ≤ φ p) :
    pavg G ρ₀ d n Q (fun p => φ (p.take i)) ≤ pavg G ρ₀ d i Q φ := by
  induction i generalizing n Q φ with
  | zero =>
    simp only [List.take_zero, pavg_zero]
    exact pavg_const_le hG n hQ (hφ _)
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pavg_succ, pavg_succ]
    simp only [List.take_succ_cons]
    gcongr with u hu
    exact ih (by omega) (nontop_of_mem hu) fun p => hφ (u :: p)

/-! ## Walks as paths -/

@[simp] lemma run_nil (Q : St V) : run G ρ₀ Q [] = Q := rfl

@[simp] lemma run_cons (Q : St V) (u : V) (p : List V) :
    run G ρ₀ Q (u :: p) = run G ρ₀ (ch G ρ₀ Q u) p := rfl

lemma run_append (Q : St V) (p q : List V) :
    run G ρ₀ Q (p ++ q) = run G ρ₀ (run G ρ₀ Q p) q := by
  induction p generalizing Q with
  | nil => rfl
  | cons u p ih => exact ih _

lemma subset_run (Q : St V) (p : List V) : Q.1 ⊆ (run G ρ₀ Q p).1 := by
  induction p generalizing Q with
  | nil => exact Finset.Subset.refl _
  | cons u p ih => exact (subset_ch Q u).trans (ih _)

lemma run_snd (Q : St V) (p : List V) : (Q.2 :: p).getLast? = some (run G ρ₀ Q p).2 := by
  induction p generalizing Q with
  | nil => rfl
  | cons u p ih =>
    rw [List.getLast?_cons_cons, run_cons, ← ih]
    rfl

/-- The labels before the last one are deleted. -/
lemma mem_run_of_take {Q : St V} {p : List V} {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    (run G ρ₀ Q (p.take i)).2 ∈ (run G ρ₀ Q (p.take j)).1 := by
  induction p generalizing Q i j with
  | nil => simp at hj; omega
  | cons u p ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [List.take_succ_cons, run_cons]
    rcases i with _ | i
    · exact subset_run _ _ (snd_mem_ch Q u)
    · rw [List.take_succ_cons, run_cons]
      exact ih (by omega) (by simpa using hj)

lemma nontop_run {n : ℕ} {Q : St V} (hQ : Nontop G Q) {p : List V} (hp : p ∈ SW G ρ₀ n Q) (i : ℕ) :
    Nontop G (run G ρ₀ Q (p.take i)) := by
  induction n generalizing Q p i with
  | zero => simp only [SW, mem_singleton] at hp; simpa [hp] using hQ
  | succ n ih =>
    simp only [SW, mem_biUnion, mem_image] at hp
    obtain ⟨u, hu, q, hq, rfl⟩ := hp
    rcases i with _ | i
    · simpa using hQ
    · exact ih (nontop_of_mem hu) hq i

/-- After at least one step the query is nontop, also from the top. -/
lemma nontop_run' {n : ℕ} {Q : St V} {p : List V} (hp : p ∈ SW G ρ₀ n Q) {i : ℕ} (hi : 1 ≤ i)
    (hn : 1 ≤ n) : Nontop G (run G ρ₀ Q (p.take i)) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [SW, mem_biUnion, mem_image] at hp
  obtain ⟨u, hu, q, hq, rfl⟩ := hp
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact nontop_run (nontop_of_mem hu) hq i

/-- The labels of a walk followed by a path from its last label outside the deleted set. -/
lemma append_path {n : ℕ} {Q : St V} {p l : List V} {z : V} {k : ℕ} (hp : p ∈ SW G ρ₀ n Q)
    (hl : l ∈ Shared.simplePaths G (run G ρ₀ Q p).2 z k) (hd : ∀ w ∈ l, w ∉ (run G ρ₀ Q p).1) :
    ∃ l' ∈ Shared.simplePaths G Q.2 z (n + k), l'.take (n + 1) = Q.2 :: p ∧
      ∀ w ∈ l', w = Q.2 ∨ w ∉ Q.1 := by
  induction n generalizing Q p with
  | zero =>
    simp only [SW, mem_singleton] at hp
    subst hp
    refine ⟨l, by simpa using hl, ?_, fun w hw => Or.inr (hd w hw)⟩
    obtain ⟨-, -, h3, -, h5⟩ := Shared.mem_simplePaths.1 hl
    cases l with
    | nil => simp at h5
    | cons a l => simpa using h3
  | succ n ih =>
    simp only [SW, mem_biUnion, mem_image] at hp
    obtain ⟨u, hu, q, hq, rfl⟩ := hp
    obtain ⟨l', h1, h2, h3⟩ := ih hq hl hd
    obtain ⟨n1, n2, n3, n4, n5⟩ := Shared.mem_simplePaths.1 h1
    have huQ := mem_slots.1 hu
    have key : ∀ w ∈ l', w ∉ Q.1 ∧ w ≠ Q.2 := fun w hw => by
      rcases h3 w hw with h | h
      · rw [ch_snd] at h; subst h
        exact ⟨huQ.2, huQ.1.ne'⟩
      · exact ⟨fun h' => h (subset_ch Q u h'), fun h' => h (h' ▸ snd_mem_ch Q u)⟩
    refine ⟨Q.2 :: l', Shared.mem_simplePaths.2 ⟨List.nodup_cons.2 ⟨fun h => (key _ h).2 rfl, n1⟩, ?_,
      rfl, ?_, by rw [List.length_cons, n5]; omega⟩, ?_, ?_⟩
    · cases l' with
      | nil => simp at n5
      | cons a l' =>
        simp only [List.head?_cons, Option.some.injEq, ch_snd] at n3
        subst n3
        exact List.isChain_cons_cons.2 ⟨huQ.1, n2⟩
    · cases l' with
      | nil => simp at n5
      | cons a l' => rwa [List.getLast?_cons_cons]
    · rw [List.take_succ_cons, h2, ch_snd]
    · intro w hw
      rcases List.mem_cons.1 hw with h | h
      · exact Or.inl h
      · exact Or.inr (key w h).1

/-! ## The operators of `Setup.lean` -/

lemma detOrd_sum (v : V) (f : Ord V → ℝ) : ∑ ρ, detOrd ρ₀ v ρ * f ρ = f (ρ₀ v) := by
  simp [detOrd, ite_mul]

lemma isOrd_detOrd (ρ₀ : V → Ord V) : IsOrd (detOrd ρ₀) := fun v =>
  ⟨fun ρ => by unfold detOrd; split_ifs <;> norm_num, by simp [detOrd]⟩

lemma sw_eq (g : St V → ℝ) (Q : St V) :
    sw G d (detOrd ρ₀) g Q = (∑ u ∈ slots G ρ₀ Q, g (ch G ρ₀ Q u)) / d := by
  rw [sw, uw, detOrd_sum, slots, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Live, ch, child]

lemma sw_iterate (g : St V → ℝ) (L : ℕ) (Q : St V) :
    (sw G d (detOrd ρ₀))^[L] g Q = pavg G ρ₀ d L Q fun p => g (run G ρ₀ Q p) := by
  induction L generalizing Q with
  | zero => simp [pavg_zero]
  | succ L ih =>
    rw [Function.iterate_succ_apply', sw_eq, pavg_succ]
    simp only [ih, run_cons]

end CriticalMixing.HardCoreUpper.Moderate
