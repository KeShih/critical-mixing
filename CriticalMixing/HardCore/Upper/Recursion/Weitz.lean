import CriticalMixing.HardCore.Upper.Recursion.Scalars
import CriticalMixing.HardCore.Upper.Interfaces

/-!
# The vacancy recursion for laws with effective activities

The recursion (4.1) is proved for any nonnegative weight `w` supported on independent sets, with the
conditional laws given vacancies. The local activity is the ratio of the weights of the configurations
that are vacant on the closed neighbourhood and the deleted set, with the label switched on and off
(`eff`). For a hard-core weight it is the activity of the label, and after a tilt `e^g` that changes by at
most `b` per flip it differs from the activity by a factor in `[e^{-b}, e^b]`.

* `po_recursion`: the recursion for `w`.
* `weitzRecursion : WeitzRecursion`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The configuration is vacant on `A`. -/
def Vac (A : Finset V) (σ : V → Bool) : Prop := ∀ v ∈ A, σ v = false

/-- The weight of the configurations that are vacant on `A`. -/
def vz (w : (V → Bool) → ℝ) (A : Finset V) : ℝ := ∑ σ, if Vac A σ then w σ else 0

/-- The weight of those that are also occupied at `v`. -/
def oz (w : (V → Bool) → ℝ) (A : Finset V) (v : V) : ℝ :=
  ∑ σ, if Vac A σ ∧ σ v = true then w σ else 0

/-- The probability that the label is occupied, given vacancy of the deleted set. -/
def po (w : (V → Bool) → ℝ) (Q : St V) : ℝ := oz w Q.1 Q.2 / vz w Q.1

/-- The effective activity of a query. -/
def eff (G : SimpleGraph V) (w : (V → Bool) → ℝ) (Q : St V) : ℝ :=
  if Q.2 ∈ Q.1 then 0 else
    (∑ σ, if Vac (Q.1 ∪ insert Q.2 (G.neighborFinset Q.2)) σ then
      w (Function.update σ Q.2 true) else 0) / vz w (Q.1 ∪ insert Q.2 (G.neighborFinset Q.2))

/-- A nonnegative weight on independent sets, positive at the empty set. -/
structure IndepWeight (G : SimpleGraph V) (w : (V → Bool) → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ w σ
  pos : 0 < w fun _ => false
  indep : ∀ σ, w σ ≠ 0 → Indep G σ

variable {G : SimpleGraph V} {w : (V → Bool) → ℝ}

theorem vz_pos (hw : IndepWeight G w) (A : Finset V) : 0 < vz w A :=
  Finset.sum_pos' (fun σ _ => by split_ifs <;> [exact hw.nonneg σ; exact le_rfl])
    ⟨fun _ => false, mem_univ _, by simpa [Vac] using hw.pos⟩

theorem oz_nonneg (hw : IndepWeight G w) (A : Finset V) (v : V) : 0 ≤ oz w A v :=
  Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hw.nonneg σ; exact le_rfl]

theorem vac_insert (A : Finset V) (v : V) (σ : V → Bool) :
    Vac (insert v A) σ ↔ σ v = false ∧ Vac A σ := by simp [Vac]

theorem vac_union (A B : Finset V) (σ : V → Bool) : Vac (A ∪ B) σ ↔ Vac A σ ∧ Vac B σ := by
  simp [Vac, or_imp, forall_and]

theorem vac_empty (σ : V → Bool) : Vac ∅ σ := by simp [Vac]

theorem vz_insert (w : (V → Bool) → ℝ) (A : Finset V) (v : V) :
    vz w (insert v A) = vz w A - oz w A v := by
  simp only [vz, oz, ← Finset.sum_sub_distrib, vac_insert]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : Vac A σ <;> cases h2 : σ v <;> simp [h1]

theorem po_nonneg (hw : IndepWeight G w) (Q : St V) : 0 ≤ po w Q :=
  div_nonneg (oz_nonneg hw _ _) (vz_pos hw _).le

theorem one_sub_po (hw : IndepWeight G w) (Q : St V) :
    1 - po w Q = vz w (insert Q.2 Q.1) / vz w Q.1 := by
  rw [vz_insert, po, sub_div, div_self (vz_pos hw _).ne']

theorem po_lt_one (hw : IndepWeight G w) (Q : St V) : po w Q < 1 := by
  have := div_pos (vz_pos hw (insert Q.2 Q.1)) (vz_pos hw Q.1)
  rw [← one_sub_po hw] at this
  linarith

/-- The joint vacancy probability of the set `N` tested in the order `ρ`. -/
theorem vz_union (hw : IndepWeight G w) (ρ : Ord V) (B N : Finset V) :
    vz w (B ∪ N) = vz w B * ∏ u ∈ N, (1 - po w (B ∪ N.filter (fun x => ρ x < ρ u), u)) := by
  induction N using Finset.induction_on_max_value (fun x => ρ x) with
  | empty => simp
  | insert a s ha hmax ih =>
    have hlt : ∀ x ∈ s, ρ x < ρ a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) fun h => ha (ρ.injective h ▸ hx)
    have e1 : (insert a s).filter (fun x => ρ x < ρ a) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, hlt x h⟩
    have e2 : ∀ u ∈ s, (insert a s).filter (fun x => ρ x < ρ u) = s.filter fun x => ρ x < ρ u := by
      intro u hu
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' (hlt u hu).not_gt
        · exact ⟨h, h'⟩
      · exact fun h => ⟨Or.inr h.1, h.2⟩
    rw [Finset.prod_insert ha, e1, Finset.prod_congr rfl fun u hu => by rw [e2 u hu],
      one_sub_po hw, mul_left_comm, ← ih, Finset.union_insert,
      div_mul_cancel₀ _ (vz_pos hw (B ∪ s)).ne']

/-- The occupied weight by a single flip: if the label is occupied, its neighbours are vacant. -/
theorem oz_eq (hw : IndepWeight G w) {A : Finset V} {v : V} (hv : v ∉ A) :
    oz w A v = ∑ σ, if Vac (A ∪ insert v (G.neighborFinset v)) σ then
      w (Function.update σ v true) else 0 := by
  have hN : ∀ u ∈ G.neighborFinset v, u ≠ v := fun u hu h => by
    rw [h, SimpleGraph.mem_neighborFinset] at hu
    exact G.loopless.irrefl v hu
  unfold oz
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ _ => Function.update σ v true) ?_ ?_ ?_ ?_
  · intro σ hσ _
    rw [mem_filter, vac_union] at hσ
    rw [mem_filter]
    refine ⟨mem_univ _, fun u hu => ?_, by simp⟩
    rw [Function.update_of_ne (fun h => hv (by rw [← h]; exact hu))]
    exact hσ.2.1 u hu
  · intro σ hσ _ τ hτ _ h
    rw [mem_filter, vac_union, vac_insert] at hσ hτ
    funext u
    by_cases hu : u = v
    · rw [hu, hσ.2.2.1, hτ.2.2.1]
    · simpa [Function.update_of_ne hu] using congrFun h u
  · intro σ hσ h0
    rw [mem_filter] at hσ
    have hi := hw.indep σ h0
    refine ⟨Function.update σ v false, ?_, ?_, ?_⟩
    · rw [mem_filter, vac_union, vac_insert]
      refine ⟨mem_univ _, fun u hu => ?_, by simp, fun u hu => ?_⟩
      · rw [Function.update_of_ne (fun h => hv (by rw [← h]; exact hu))]
        exact hσ.2.1 u hu
      · rw [Function.update_of_ne (hN u hu)]
        have := hi v u ((SimpleGraph.mem_neighborFinset _ _ _).1 hu)
        simpa [hσ.2.2] using this
    · rwa [Function.update_idem, ← hσ.2.2, Function.update_eq_self]
    · rw [Function.update_idem, ← hσ.2.2, Function.update_eq_self]
  · intro σ _ _
    rfl

/-- The vacancy recursion (4.1) for the conditional laws of `w` given vacancies. -/
theorem po_recursion (hw : IndepWeight G w) (ρ : Ord V) (Q : St V) :
    po w Q = par (eff G w Q) (G.neighborFinset Q.2) fun u => po w (child G ρ Q u) := by
  obtain ⟨A, v⟩ := Q
  by_cases hv : v ∈ A
  · have h0 : oz w A v = 0 := Finset.sum_eq_zero fun σ _ => by
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [h1 v hv] at h2
      exact absurd h2 (by decide)
    simp [po, h0, eff, hv, par]
  have hZ := vz_pos hw A
  have hZ1 := vz_pos hw (insert v A)
  have hZ2 := vz_pos hw (A ∪ insert v (G.neighborFinset v))
  have hO : oz w A v = eff G w (A, v) * vz w (A ∪ insert v (G.neighborFinset v)) := by
    rw [eff, ite_eq_right hv, div_mul_cancel₀ _ hZ2.ne', oz_eq hw hv]
  have hP := vz_union hw ρ (insert v A) (G.neighborFinset v)
  have e : ∀ B : Finset V, insert v A ∪ B = A ∪ insert v B := fun B => by
    rw [Finset.insert_union, Finset.union_insert]
  simp only [e] at hP
  have hI := vz_insert w A v
  change oz w A v / vz w A = _
  simp only [par, child]
  set P := ∏ u ∈ G.neighborFinset v, (1 - po w (A ∪ insert v
    ((G.neighborFinset v).filter fun x => ρ x < ρ u), u)) with hPdef
  set a := eff G w (A, v)
  rw [hP] at hO
  have h1 : vz w A = vz w (insert v A) * (1 + a * P) := by linarith
  have h2 : 0 < 1 + a * P := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hZ1.le h
    linarith
  rw [hO, h1, div_eq_div_iff (mul_pos hZ1 h2).ne' h2.ne']
  ring

/-- Bounds for the effective activity from bounds for single flips. -/
theorem eff_bounds (hw : IndepWeight G w) {l₁ l₂ : ℝ} {Q : St V} (hQ : Q.2 ∉ Q.1)
    (h : ∀ σ, w σ ≠ 0 → Vac (insert Q.2 (G.neighborFinset Q.2)) σ →
      l₁ * w σ ≤ w (Function.update σ Q.2 true) ∧ w (Function.update σ Q.2 true) ≤ l₂ * w σ)
    (h0 : ∀ σ, w σ = 0 → Vac (insert Q.2 (G.neighborFinset Q.2)) σ →
      w (Function.update σ Q.2 true) = 0) :
    l₁ ≤ eff G w Q ∧ eff G w Q ≤ l₂ := by
  have hZ := vz_pos hw (Q.1 ∪ insert Q.2 (G.neighborFinset Q.2))
  have key : ∀ σ, Vac (Q.1 ∪ insert Q.2 (G.neighborFinset Q.2)) σ →
      l₁ * w σ ≤ w (Function.update σ Q.2 true) ∧ w (Function.update σ Q.2 true) ≤ l₂ * w σ := by
    intro σ hσ
    rw [vac_union] at hσ
    by_cases hz : w σ = 0
    · rw [h0 σ hz hσ.2, hz]; simp
    · exact h σ hz hσ.2
  rw [eff, ite_eq_right hQ, le_div_iff₀ hZ, div_le_iff₀ hZ, vz, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun σ _ => ?_
  · split_ifs with hσ
    · exact (key σ hσ).1
    · simp
  · split_ifs with hσ
    · exact (key σ hσ).2
    · simp

/-! ## Hard-core weights -/

/-- Switching on a label with a vacant neighbourhood multiplies the weight by its activity. -/
theorem hcW_update (G : SimpleGraph V) (ℓ : V → ℝ) {σ : V → Bool} {v : V}
    (h : Vac (insert v (G.neighborFinset v)) σ) :
    hcW G ℓ (Function.update σ v true) = ℓ v * hcW G ℓ σ := by
  rw [vac_insert] at h
  have hi : Indep G (Function.update σ v true) ↔ Indep G σ := by
    constructor
    · intro H a b hab hs
      have ha : a ≠ v := fun e => by rw [e, h.1] at hs; exact absurd hs.1 (by decide)
      have hb : b ≠ v := fun e => by rw [e, h.1] at hs; exact absurd hs.2 (by decide)
      refine H a b hab ?_
      rwa [Function.update_of_ne ha, Function.update_of_ne hb]
    · intro H a b hab hs
      by_cases ha : a = v
      · subst ha
        have hb := h.2 b ((SimpleGraph.mem_neighborFinset _ _ _).2 hab)
        rw [Function.update_of_ne hab.ne', hb] at hs
        exact absurd hs.2 (by decide)
      by_cases hb : b = v
      · subst hb
        have ha' := h.2 a ((SimpleGraph.mem_neighborFinset _ _ _).2 hab.symm)
        rw [Function.update_of_ne ha, ha'] at hs
        exact absurd hs.1 (by decide)
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at hs
      exact H a b hab hs
  unfold hcW
  simp only [hi]
  split_ifs
  · rw [← Finset.mul_prod_erase univ _ (mem_univ v), ← Finset.mul_prod_erase univ _ (mem_univ v)]
    simp only [Function.update_self, ite_true, h.1, Bool.false_eq_true, ite_false, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hu)]
  · rw [mul_zero]

theorem hcW_indepWeight (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) :
    IndepWeight G (hcW G ℓ) where
  nonneg σ := by
    unfold hcW
    split_ifs
    · exact Finset.prod_nonneg fun v _ => by split_ifs <;> [exact hℓ v; exact zero_le_one]
    · exact le_rfl
  pos := by simp [hcW, Indep]
  indep σ h := by
    by_contra hi
    exact h (by rw [hcW, ite_eq_right hi])

/-- Deleting a set is conditioning on its vacancy. -/
theorem hcW_cut (G : SimpleGraph V) (ℓ : V → ℝ) (A : Finset V) (σ : V → Bool) :
    hcW G (cut ℓ A) σ = if Vac A σ then hcW G ℓ σ else 0 := by
  unfold hcW
  by_cases hA : Vac A σ
  · rw [ite_eq_left hA]
    split_ifs
    · refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ A
      · simp [hA v hv]
      · simp [cut, hv]
    · rfl
  · rw [ite_eq_right hA]
    simp only [Vac, not_forall] at hA
    obtain ⟨v, hv, hs⟩ := hA
    split_ifs
    · refine Finset.prod_eq_zero (mem_univ v) ?_
      rw [ite_eq_left (by simpa using hs), cut, ite_eq_left hv]
    · rfl

/-- The occupation probability under `gibbs w` is `po w` at the query with nothing deleted. -/
theorem occ_gibbs (w : (V → Bool) → ℝ) (v : V) : occ (gibbs w) v = po w (∅, v) := by
  rw [occ_eq_sum, po, oz, vz, Finset.sum_div]
  simp only [vac_empty, true_and, ite_true]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [gibbs]

theorem pr_eq_po (G : SimpleGraph V) (ℓ : V → ℝ) (Q : St V) : pr G ℓ Q = po (hcW G ℓ) Q := by
  rw [pr, hc, occ_gibbs, po, po, oz, oz, vz, vz]
  simp only [hcW_cut, vac_empty, true_and, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by by_cases h : σ Q.2 = true <;> simp [h]

theorem eff_hcW (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) :
    eff G (hcW G ℓ) Q = cut ℓ Q.1 Q.2 := by
  by_cases hQ : Q.2 ∈ Q.1
  · rw [eff, ite_eq_left hQ, cut, ite_eq_left hQ]
  · rw [cut, ite_eq_right hQ]
    have := eff_bounds (hcW_indepWeight G hℓ) (l₁ := ℓ Q.2) (l₂ := ℓ Q.2) hQ
      (fun σ _ h => by rw [hcW_update G ℓ h]; exact ⟨le_rfl, le_rfl⟩)
      (fun σ h0 h => by rw [hcW_update G ℓ h, h0, mul_zero])
    exact le_antisymm this.2 this.1

/-- The vacancy recursion (4.1). -/
theorem _root_.CriticalMixing.HardCoreUpper.weitzRecursion : WeitzRecursion := by
  intro V _ _ G ℓ hℓ ρ Q
  have := po_recursion (hcW_indepWeight G hℓ) ρ Q
  rw [eff_hcW G hℓ] at this
  simpa only [pr_eq_po] using this

theorem pr_nonneg (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : 0 ≤ pr G ℓ Q := by
  rw [pr_eq_po]; exact po_nonneg (hcW_indepWeight G hℓ) Q

theorem pr_lt_one (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : pr G ℓ Q < 1 := by
  rw [pr_eq_po]; exact po_lt_one (hcW_indepWeight G hℓ) Q

theorem cut_empty (ℓ : V → ℝ) : cut ℓ ∅ = ℓ := by funext v; simp [cut]

theorem cut_nonneg {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (A : Finset V) (v : V) : 0 ≤ cut ℓ A v := by
  unfold cut; split_ifs <;> [exact le_rfl; exact hℓ v]

theorem cut_le {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (A : Finset V) (v : V) : cut ℓ A v ≤ ℓ v := by
  unfold cut; split_ifs <;> [exact hℓ v; exact le_rfl]

theorem pr_empty (G : SimpleGraph V) (ℓ : V → ℝ) (v : V) : pr G ℓ (∅, v) = occ (hc G ℓ) v := by
  simp only [pr, cut_empty]

/-- The marginal of a query is at most `ℓ / (1 + ℓ)`, hence in the input range of Lemma 4.1. -/
theorem pr_le_qMax {d : ℕ} {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) (h : ∀ v, ℓ v ≤ Real.exp 1 * lamC d)
    (Q : St V) : pr G ℓ Q ≤ qMax d := by
  rw [weitzRecursion V G ℓ hℓ (Fintype.equivFin V) Q]
  exact par_le_qMax (cut_nonneg hℓ _ _) ((cut_le hℓ _ _).trans (h _))
    fun u _ => ⟨pr_nonneg G hℓ _, (pr_lt_one G hℓ _).le⟩

end CriticalMixing.HardCoreUpper.Recursion
