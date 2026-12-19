import CriticalMixing.Ising.Lower.Expansion
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The worm identity

A state is a pair `(F, (u, v))` with `F ⊆ E(G)` and `Par F u v`, with weight `t ^ |F|`. Deleting an edge `vw ∈ F` at
the end `v` gives a state `(F', (u, w))` with `vw ∉ F'`, and this is a bijection. On a `Δ`-regular graph with
`t Δ = 1 + t` it yields `worm_ineq`: up to the boundary term `|F| < L`, states whose end is isolated in `F` are
outweighed by states whose end has degree at least two.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

variable {W : Type*} [Fintype W] [DecidableEq W]

section Degree

lemma deg_eq_card (F : Finset (Sym2 W)) (v : W) :
    deg F v = #{w | s(v, w) ∈ F} := by
  unfold deg
  symm
  refine card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simpa using hw
  · intro a _ b _ h
    exact Sym2.congr_right.1 h
  · intro e he
    rw [mem_filter] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 he.2
    exact ⟨w, by simpa using he.1, rfl⟩

/-- The number of vertices met by `F` is at most `2 |F|`. -/
lemma card_support_le (F : Finset (Sym2 W)) : #{z | 1 ≤ deg F z} ≤ 2 * #F := by
  calc #{z | 1 ≤ deg F z} ≤ ∑ z, deg F z := by
        rw [card_filter]
        exact sum_le_sum fun z _ => by split_ifs <;> omega
    _ = ∑ e ∈ F, #{z | z ∈ e} := by
        simp only [deg, card_filter]
        rw [sum_comm]
    _ ≤ ∑ e ∈ F, 2 := by
        refine sum_le_sum fun e _ => ?_
        induction e with
        | _ a b =>
          have : ({z | z ∈ s(a, b)} : Finset W) ⊆ {a, b} := by
            intro z hz
            simpa using hz
          exact (card_le_card this).trans card_le_two
    _ = 2 * #F := by rw [sum_const, smul_eq_mul, mul_comm]

/-- An end of a worm that is not closed has positive degree. -/
lemma eq_of_par_of_deg {F : Finset (Sym2 W)} {u v : W} (h : Par F u v) (hv : deg F v = 0) : u = v := by
  by_contra huv
  have := h v
  simp [hv, Ne.symm huv] at this

end Degree

variable (G : SimpleGraph W) [DecidableRel G.Adj]

lemma not_isDiag_of_subset {F : Finset (Sym2 W)} (hF : F ⊆ G.edgeFinset) : ∀ e ∈ F, ¬ e.IsDiag :=
  fun _ he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 (hF he))

/-- Deleting an edge is a bijection between the edge sets containing it and the others. -/
lemma sum_delete (φ : Finset (Sym2 W) → W → W → ℝ) :
    ∑ v, ∑ w, ∑ F ∈ G.edgeFinset.powerset, (if G.Adj v w ∧ s(v, w) ∈ F then φ F v w else 0)
      = ∑ v, ∑ w, ∑ F ∈ G.edgeFinset.powerset,
          if G.Adj v w ∧ s(v, w) ∉ F then φ (insert s(v, w) F) v w else 0 := by
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hvw : G.Adj v w
  · simp only [hvw, true_and]
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fun F => F.erase s(v, w)) (fun F => insert s(v, w) F) ?_ ?_ ?_ ?_ ?_
    · intro F hF
      simp only [mem_filter, mem_powerset] at hF ⊢
      exact ⟨(erase_subset _ _).trans hF.1, notMem_erase _ _⟩
    · intro F hF
      simp only [mem_filter, mem_powerset] at hF ⊢
      exact ⟨insert_subset (by simpa using hvw) hF.1, mem_insert_self _ _⟩
    · intro F hF
      simp only [mem_filter] at hF
      exact insert_erase hF.2
    · intro F hF
      simp only [mem_filter] at hF
      exact erase_insert hF.2
    · intro F hF
      simp only [mem_filter] at hF
      rw [insert_erase hF.2]
  · simp [hvw]

/-- The weighted sum over worm states. -/
def wsum (t : ℝ) (φ : Finset (Sym2 W) → W → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ F ∈ G.edgeFinset.powerset, if Par F u v then t ^ #F * φ F v else 0

variable {G}

lemma wsum_le_wsum {t : ℝ} (ht : 0 ≤ t) {φ ψ : Finset (Sym2 W) → W → ℝ}
    (h : ∀ F ⊆ G.edgeFinset, ∀ v, φ F v ≤ ψ F v) : wsum G t φ ≤ wsum G t ψ := by
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun F hF => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h F (mem_powerset.1 hF) v) (by positivity)
  · exact le_rfl

lemma wsum_congr {t : ℝ} {φ ψ : Finset (Sym2 W) → W → ℝ}
    (h : ∀ F ⊆ G.edgeFinset, ∀ v, φ F v = ψ F v) : wsum G t φ = wsum G t ψ := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun F hF => ?_
  rw [h F (mem_powerset.1 hF) v]

lemma wsum_add (t : ℝ) (φ ψ : Finset (Sym2 W) → W → ℝ) :
    wsum G t (fun F v => φ F v + ψ F v) = wsum G t φ + wsum G t ψ := by
  simp only [wsum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun F _ => ?_
  split_ifs <;> ring

lemma wsum_mul (t c : ℝ) (φ : Finset (Sym2 W) → W → ℝ) :
    wsum G t (fun F v => c * φ F v) = c * wsum G t φ := by
  simp only [wsum, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun F _ => ?_
  split_ifs <;> ring

/-- **The worm identity.** -/
theorem worm_identity (t : ℝ) (ψ : ℕ → ℕ → ℝ) :
    wsum G t (fun F v => ψ #F (deg F v) * deg F v)
      = t * wsum G t (fun F w => ∑ v, if G.Adj v w ∧ s(v, w) ∉ F then
          ψ (#F + 1) (deg F v + 1) else 0) := by
  have key : ∀ u, ∑ v, ∑ F ∈ G.edgeFinset.powerset,
        (if Par F u v then t ^ #F * (ψ #F (deg F v) * deg F v) else 0)
      = ∑ w, ∑ F ∈ G.edgeFinset.powerset, if Par F u w then t ^ #F *
          (t * ∑ v, if G.Adj v w ∧ s(v, w) ∉ F then ψ (#F + 1) (deg F v + 1) else 0) else 0 := by
    intro u
    have h1 := sum_delete G fun F v _ => if Par F u v then t ^ #F * ψ #F (deg F v) else 0
    have h2 : ∀ v, ∑ w, ∑ F ∈ G.edgeFinset.powerset, (if G.Adj v w ∧ s(v, w) ∈ F then
          (if Par F u v then t ^ #F * ψ #F (deg F v) else 0) else 0)
        = ∑ F ∈ G.edgeFinset.powerset,
          (if Par F u v then t ^ #F * (ψ #F (deg F v) * deg F v) else 0) := by
      intro v
      rw [sum_comm]
      refine sum_congr rfl fun F hF => ?_
      have hF' := mem_powerset.1 hF
      rw [deg_eq_card F v, card_filter]
      have : ∀ w, (G.Adj v w ∧ s(v, w) ∈ F) ↔ s(v, w) ∈ F := fun w =>
        ⟨fun h => h.2, fun h => ⟨by simpa using hF' h, h⟩⟩
      simp_rw [this]
      split_ifs
      · push_cast
        rw [← mul_assoc, mul_sum]
        exact sum_congr rfl fun w _ => by split_ifs <;> simp
      · simp
    simp_rw [← h2, h1]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun F _ => ?_
    by_cases hP : Par F u w
    · rw [ite_eq_left hP, mul_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj v w ∧ s(v, w) ∉ F
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ((par_insert h.1.ne h.2).2 hP), card_insert_of_notMem h.2,
          deg_insert h.1.ne h.2]
        simp [h.1.ne, pow_succ]
        ring
      · rw [ite_eq_right h, ite_eq_right h]; simp
    · rw [ite_eq_right hP]
      refine sum_eq_zero fun v _ => ?_
      by_cases h : G.Adj v w ∧ s(v, w) ∉ F
      · rw [ite_eq_left h, ite_eq_right fun h' => hP ((par_insert h.1.ne h.2).1 h')]
      · rw [ite_eq_right h]
  rw [← wsum_mul]
  exact sum_congr rfl fun u _ => key u

/-- The free edges at the end of a worm on a regular graph. -/
lemma card_free {Δ : ℕ} (hG : ∀ v, G.degree v = Δ) {F : Finset (Sym2 W)} (hF : F ⊆ G.edgeFinset)
    (w : W) : (∑ v, if G.Adj v w ∧ s(v, w) ∉ F then (1 : ℝ) else 0) = Δ - deg F w := by
  have h1 : (∑ v, if G.Adj v w then (1 : ℝ) else 0) = Δ := by
    rw [← hG w, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun v _ => by simp [G.adj_comm]
  have h2 : (∑ v, if s(v, w) ∈ F then (1 : ℝ) else 0) = deg F w := by
    rw [deg_eq_card F w, card_filter]
    push_cast
    exact sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
  rw [eq_sub_iff_add_eq, ← h1, ← h2, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : s(v, w) ∈ F
  · have : G.Adj v w := by simpa using hF h
    simp [h, this]
  · simp [h]

/-- **Isolated ends are outweighed by intersections**, up to the boundary `|F| < L`. -/
theorem worm_ineq {Δ : ℕ} (hG : ∀ v, G.degree v = Δ) {t : ℝ} (ht : 0 < t) (htΔ : t * Δ = 1 + t) (L : ℕ) :
    wsum G t (fun F v => if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0)
      ≤ wsum G t (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
        + wsum G t (fun F _ => if #F < L then 1 else 0) := by
  have h1 := worm_identity (G := G) t fun n _ => ((L - n : ℕ) : ℝ)
  have h2 : t * wsum G t (fun F w => ∑ v, if G.Adj v w ∧ s(v, w) ∉ F then
        ((L - (#F + 1) : ℕ) : ℝ) else 0)
      = wsum G t (fun F w => t * (((L - #F : ℕ) : ℝ) - if #F < L then 1 else 0) * (Δ - deg F w)) := by
    rw [← wsum_mul]
    refine wsum_congr fun F hF w => ?_
    rw [← card_free hG hF w, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h h'
    · rw [← Nat.sub_sub, Nat.cast_sub (by omega)]; simp
    · rw [show L - (#F + 1) = 0 by omega, show L - #F = 0 by omega]; simp
    · simp
    · simp
  rw [h2] at h1
  -- pointwise comparison after adding the identity
  have h3 : (1 + t) * wsum G t (fun F v => if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0)
      + wsum G t (fun F v => ((L - #F : ℕ) : ℝ) * deg F v)
      ≤ (1 + t) * (wsum G t (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
        + wsum G t (fun F _ => if #F < L then 1 else 0))
      + wsum G t (fun F w => t * (((L - #F : ℕ) : ℝ) - if #F < L then 1 else 0) * (Δ - deg F w)) := by
    rw [← wsum_add, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
    refine wsum_le_wsum ht.le fun F hF v => ?_
    have hb : (0 : ℝ) ≤ if #F < L then 1 else 0 := by split_ifs <;> norm_num
    have ha : (0 : ℝ) ≤ ((L - #F : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize (if #F < L then (1 : ℝ) else 0) = b at hb ⊢
    generalize ((L - #F : ℕ) : ℝ) = a at ha ⊢
    have hbd : 0 ≤ t * b * deg F v := by positivity
    have e1 : t * (a - b) * (Δ - deg F v) = (a - b) * (1 + t) - t * a * deg F v + t * b * deg F v := by
      linear_combination (a - b) * htΔ
    rw [e1]
    rcases Nat.lt_or_ge (deg F v) 2 with hd | hd
    · rw [ite_eq_right (by omega : ¬ 2 ≤ deg F v)]
      rcases Nat.eq_zero_or_pos (deg F v) with h0 | h0
      · simp only [h0, ite_true, Nat.cast_zero]; linarith
      · have h0' : deg F v = 1 := by omega
        simp only [h0', one_ne_zero, ite_false, Nat.cast_one] at hbd ⊢
        linarith
    · rw [ite_eq_right (by omega : ¬ deg F v = 0), ite_eq_left hd]
      have : 0 ≤ a * (1 + t) := by positivity
      linarith
  have h4 : (1 + t) * wsum G t (fun F v => if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0)
      ≤ (1 + t) * (wsum G t (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
        + wsum G t (fun F _ => if #F < L then 1 else 0)) := by linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

end CriticalMixing.IsingLower
