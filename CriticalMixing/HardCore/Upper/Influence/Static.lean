import CriticalMixing.HardCore.Upper.Influence.Walk
import CriticalMixing.HardCore.Upper.Influence.Scales
import CriticalMixing.Shared.Counting

/-!
# Rows and columns of the static walk

* `sw_one_nontop_le`, `sw_one_top_le`: the total mass after `l` steps.
* `sw_label_le`: the mass at a label `z` is at most `d ^ (-l)` times the number of simple paths with `l`
  edges to `z`, since the orders required by a path have probability at most one.
* `staticWalkSums`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ}

/-! ## Rows -/

theorem sw_one_nontop_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hΩ : IsOrd Ω) :
    ∀ (l : ℕ) (Q : St V), Nontop G Q → (sw G d Ω)^[l] (fun _ => 1) Q ≤ 1
  | 0, _, _ => le_rfl
  | l + 1, Q, hQ => by
    rw [Function.iterate_succ_apply']
    refine (uw_le_of_le hΩ (by omega) (card_slots_nontop hG hQ) zero_le_one
      fun Q' hQ' _ => sw_one_nontop_le hd hG hΩ l Q' hQ').trans ?_
    rw [div_self (by positivity), one_mul]

theorem sw_one_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hΩ : IsOrd Ω) (l : ℕ) (Q : St V) :
    (sw G d Ω)^[l] (fun _ => 1) Q ≤ aa d := by
  cases l with
  | zero => exact one_le_aa hd
  | succ l =>
    rw [Function.iterate_succ_apply']
    refine (uw_le_of_le hΩ (by omega) (card_slots_le hG Q) zero_le_one
      fun Q' hQ' _ => sw_one_nontop_le hd hG hΩ l Q' hQ').trans (le_of_eq ?_)
    rw [aa, mul_one]; push_cast; rfl

/-! ## Columns -/

/-- The simple paths from `v` to `z` with `l` edges that avoid `A` after their first vertex. -/
def avoid (G : SimpleGraph V) (z : V) (l : ℕ) (A : Finset V) (v : V) : Finset (List V) :=
  (Shared.simplePaths G v z l).filter fun γ => ∀ w ∈ γ.tail, w ∉ A

theorem sum_avoid_le (z : V) (l : ℕ) (ρ : Ord V) (Q : St V) :
    ∑ u ∈ (G.neighborFinset Q.2).filter (fun u => u ∉ (child G ρ Q u).1),
      (avoid G z l (child G ρ Q u).1 u).card ≤ (avoid G z (l + 1) Q.1 Q.2).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun x => Q.2 :: x.2) ?_ ?_
  · rintro ⟨u, γ⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, avoid,
      Shared.mem_simplePaths, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨⟨hadj, hu⟩, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := hx
    cases γ with
    | nil => simp at h5
    | cons b γ =>
      have hb : b = u := by simpa using h3
      subst hb
      have hA : ∀ w ∈ b :: γ, w ∉ (child G ρ Q b).1 := by
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hu
        · exact h6 w hw
      have hv : Q.2 ∉ b :: γ := fun h => hA _ h
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      simp only [Finset.mem_coe, avoid, Finset.mem_filter, Shared.mem_simplePaths]
      refine ⟨⟨List.nodup_cons.2 ⟨hv, h1⟩, List.isChain_cons_cons.2 ⟨hadj, h2⟩, rfl, ?_, ?_⟩, ?_⟩
      · simpa using h4
      · simpa using h5
      · intro w hw h
        exact hA w hw (Finset.mem_union_left _ h)
  · rintro ⟨u, γ⟩ hx ⟨u', γ'⟩ hx' h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, avoid,
      Shared.mem_simplePaths] at hx hx'
    have hγ : γ = γ' := by simpa using h
    subst hγ
    have : some u = some u' := hx.2.1.2.2.1.symm.trans hx'.2.1.2.2.1
    obtain rfl : u = u' := by simpa using this
    rfl

/-- The mass of the static walk at a label is bounded by a count of simple paths. -/
theorem sw_label_le (hd : 0 < d) (hΩ : IsOrd Ω) (z : V) : ∀ (l : ℕ) (Q : St V),
    (sw G d Ω)^[l] (fun Q => if Q.2 = z then 1 else 0) Q ≤
      ((avoid G z l Q.1 Q.2).card : ℝ) / (d : ℝ) ^ l
  | 0, Q => by
    rw [Function.iterate_zero, id_eq, pow_zero, div_one]
    split_ifs with h
    · have : [Q.2] ∈ avoid G z 0 Q.1 Q.2 := by
        simp [avoid, Shared.mem_simplePaths, h]
      exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
    · exact Nat.cast_nonneg _
  | l + 1, Q => by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Function.iterate_succ_apply']
    refine ord_sum_le hΩ _ fun ρ => ?_
    rw [pow_succ, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hd'.le
    have h : ∀ u, Live (fun _ => (1 : ℝ)) (child G ρ Q u) ↔ u ∉ (child G ρ Q u).1 := fun u =>
      ⟨fun h => h.1, fun h => ⟨h, one_ne_zero⟩⟩
    simp only [h]
    rw [← Finset.sum_filter]
    calc _ ≤ ∑ u ∈ (G.neighborFinset Q.2).filter (fun u => u ∉ (child G ρ Q u).1),
          ((avoid G z l (child G ρ Q u).1 u).card : ℝ) / (d : ℝ) ^ l :=
          Finset.sum_le_sum fun u _ => sw_label_le hd hΩ z l (child G ρ Q u)
      _ ≤ _ := by
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast sum_avoid_le z l ρ Q

/-- The rows and columns of the static walk (end of Section 6). -/
theorem staticWalkSums : StaticWalkSums := by
  intro V _ _ G d Ω hd hG hΩ l z
  refine ⟨sw_one_le hd hG hΩ l _, ?_⟩
  have h1 : ∑ i, (sw G d Ω)^[l] (fun Q => if Q.2 = z then 1 else 0) (∅, i) ≤
      ∑ i, ((Shared.simplePaths G z i l).card : ℝ) / (d : ℝ) ^ l := by
    refine Finset.sum_le_sum fun i _ => (sw_label_le (by omega) hΩ z l (∅, i)).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Shared.card_simplePaths_comm]
    exact_mod_cast Finset.card_filter_le _ _
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp only [pow_zero, div_one]
    exact (Shared.sum_pathWeight_zero_le G z).trans (one_le_aa hd)
  · exact Shared.sum_pathWeight_level_le (by omega) hG z hl

end CriticalMixing.HardCoreUpper
