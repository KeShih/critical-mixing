import CriticalMixing.HardCore.Upper.Moderate.Walk

/-!
# Free sets of records

`Fr Y` is the free set of the record `Y`, and `ers Y z` is the record after erasing the full
observation at `z`. Observing `z` again has the same effect on the free set as pinning `z`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {lam : V → ℝ} {r : ℝ}

/-- The free set of a record. -/
def Fr (G : SimpleGraph V) (lam : V → ℝ) (r : ℝ) (Y : Rec V) : Finset V :=
  univ.filter fun v => act G lam r Y v ≠ 0

/-- The record without the full observation at `z`. -/
def ers (Y : Rec V) (z : V) : Rec V := ⟨Y.S.erase z, Y.O.erase z, Y.R⟩

lemma mem_Fr {Y : Rec V} {v : V} :
    v ∈ Fr G lam r Y ↔ lam v ≠ 0 ∧ v ∉ Y.S ∧ v ∉ Y.R ∧ ∀ u ∈ Y.O ∪ Y.R, ¬G.Adj u v := by
  simp only [Fr, act, mem_filter, mem_univ, true_and, ne_eq, ite_eq_left_iff, not_or, not_exists,
    not_and, mul_eq_zero, (Real.exp_pos (-r)).ne', or_false, Classical.not_imp]
  tauto

lemma act_eq (Y : Rec V) : act G lam r Y = freeAct lam r (Fr G lam r Y) := by
  funext v
  by_cases hv : v ∈ Fr G lam r Y
  · rw [freeAct, ite_eq_left hv]
    have h := mem_Fr.1 hv
    rw [act, ite_eq_right]
    push Not
    exact h.2
  · rw [freeAct, ite_eq_right hv]
    simpa [Fr] using hv

omit [Fintype V] in
lemma ers_obs (X : V → Bool) (S E : Finset V) (z : V) :
    ers (obs X S E) z = obs X (S.erase z) E := by
  simp only [ers, obs, Rec.mk.injEq, true_and, and_true]
  ext v; simp only [mem_erase, mem_filter]; tauto

lemma mem_Fr_obs {X : V → Bool} {S E : Finset V} {v : V} :
    v ∈ Fr G lam r (obs X S E) ↔ lam v ≠ 0 ∧ v ∉ S ∧ ¬(v ∈ E ∧ X v = true) ∧
      ∀ u, (u ∈ S ∨ u ∈ E) → X u = true → ¬G.Adj u v := by
  rw [mem_Fr]
  simp only [obs, mem_filter, mem_union]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun u hu hX => h4 u (hu.imp (⟨·, hX⟩) (⟨·, hX⟩))⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun u hu => h4 u (hu.imp (·.1) (·.1)) (hu.elim (·.2) (·.2))⟩

lemma Fr_anti {X : V → Bool} {S S' E : Finset V} (h : S ⊆ S') :
    Fr G lam r (obs X S' E) ⊆ Fr G lam r (obs X S E) := fun v hv => by
  rw [mem_Fr_obs] at hv ⊢
  exact ⟨hv.1, fun h' => hv.2.1 (h h'), hv.2.2.1, fun u hu => hv.2.2.2 u (hu.imp_left (h ·))⟩

/-- An observed site is not free. -/
lemma notMem_Fr {X : V → Bool} {S E : Finset V} {v : V} (h : v ∈ S) :
    v ∉ Fr G lam r (obs X S E) := fun hv => (mem_Fr_obs.1 hv).2.1 h

/-- Observing a free site is the same as pinning it. -/
lemma Fr_pin {X : V → Bool} {S E : Finset V} {z : V} (hz : z ∈ S)
    (hf : z ∈ Fr G lam r (obs X (S.erase z) E)) :
    Fr G lam r (obs X S E) = pinFree G (Fr G lam r (obs X (S.erase z) E)) z (X z) := by
  have h3 := (mem_Fr_obs.1 hf).2.2.1
  ext v
  unfold pinFree
  cases hX : X z
  · simp only [Bool.false_eq_true, ite_false, mem_erase, mem_Fr_obs]
    constructor
    · rintro ⟨a, b, c, e⟩
      exact ⟨fun h => b (h ▸ hz), a, fun h => b h.2, c, fun u hu => e u (hu.imp_left (·.2))⟩
    · rintro ⟨a, b, c, e, f⟩
      refine ⟨b, fun h => c ⟨a, h⟩, e, fun u hu hXu => ?_⟩
      have : u ≠ z := fun h => by rw [h, hX] at hXu; cases hXu
      exact f u (hu.imp_left (⟨this, ·⟩)) hXu
  · simp only [ite_true, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or, mem_Fr_obs,
      mem_erase]
    constructor
    · rintro ⟨a, b, c, e⟩
      exact ⟨⟨a, fun h => b h.2, c, fun u hu => e u (hu.imp_left (·.2))⟩, fun h => b (h ▸ hz),
        e z (Or.inl hz) hX⟩
    · rintro ⟨⟨a, b, c, e⟩, f, g⟩
      refine ⟨a, fun h => b ⟨f, h⟩, c, fun u hu hXu => ?_⟩
      by_cases h : u = z
      · rw [h]; exact g
      · exact e u (hu.imp_left (⟨h, ·⟩)) hXu

/-! ## Monotonicity in the free set -/

lemma cand_mono {d : ℕ} {t : ℝ} {F F' : Finset V} (h : F ⊆ F') (Q : St V) :
    cand G d t F Q ⊆ cand G d t F' Q := fun z hz => by
  simp only [cand, mem_filter, mem_univ, true_and] at hz ⊢
  obtain ⟨l, hl, hw⟩ := hz
  exact ⟨l, hl, fun w hwl => ⟨(hw w hwl).1, h (hw w hwl).2⟩⟩

lemma mem_of_cand {d : ℕ} {t : ℝ} {F : Finset V} {Q : St V} {z : V} (hz : z ∈ cand G d t F Q) :
    z ∈ F := by
  simp only [cand, mem_filter, mem_univ, true_and] at hz
  obtain ⟨l, hl, hw⟩ := hz
  exact (hw z (List.mem_of_getLast? (Shared.mem_simplePaths.1 hl).2.2.2.1)).2

lemma regMass_mono {d : ℕ} {t : ℝ} {F F' : Finset V} (h : F ⊆ F') (Q : St V) :
    regMass G d t lam F Q ≤ regMass G d t lam F' Q := by
  unfold regMass
  refine Finset.sum_le_sum fun z _ => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 (Finset.card_le_card ?_)
  refine Finset.monotone_filter_right _ fun l _ hl => ⟨hl.1, fun w hw => ?_⟩
  have := hl.2 w hw
  exact ⟨this.1, h this.2.1, this.2.2⟩

/-- The query is regular at tolerance `ε`. -/
def Reg (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (ε : ℝ) (F : Finset V) (Q : St V) :
    Prop := 1 - ε ≤ regMass G d t lam F Q

lemma Reg.mono {d : ℕ} {t ε ε' : ℝ} {F F' : Finset V} {Q : St V} (h : Reg G d t lam ε F Q)
    (hF : F ⊆ F') (hε : ε ≤ ε') : Reg G d t lam ε' F' Q := by
  have := regMass_mono (G := G) (d := d) (t := t) (lam := lam) hF Q
  unfold Reg at *
  linarith

end CriticalMixing.HardCoreUpper.Moderate
