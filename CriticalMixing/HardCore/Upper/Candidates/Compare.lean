import CriticalMixing.HardCore.Upper.Candidates.Embedded
import CriticalMixing.HardCore.Upper.Candidates.Queries

/-!
# Tools for the two comparisons

`TreeCmp C` is the body of `TreeComparison` with its constant. `Reach S w` says that the word `w` only
uses the slots `S`. `activity` bounds the activities met by a successful proposal.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `TreeComparison` with a given constant. -/
def TreeCmp (C : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) (D : List ι → Finset ι),
    (D []).card ≤ d + 1 → (∀ w, w ≠ [] → (D w).card ≤ d) →
    ∀ (l l' p p' : List ι → ℝ) (Bad : List ι → Prop) (k : ℕ) (γ : ℝ), 1 ≤ k → 0 ≤ γ →
      (∀ w, 0 ≤ l w ∧ l w ≤ lamC d ∧ 0 ≤ l' w ∧ l' w ≤ lamC d) →
      (∀ w, 0 ≤ p w ∧ p w ≤ qMax d ∧ 0 ≤ p' w ∧ p' w ≤ qMax d) →
      (∀ w : List ι, w.length < k → (∀ w', w' <+: w → ¬Bad w') →
        p w = par (l w) (D w) (fun i => p (w ++ [i])) ∧
        p' w = par (l' w) (D w) (fun i => p' (w ++ [i])) ∧
        ((l w = 0 ∧ l' w = 0) ∨
          (0 < l w ∧ 0 < l' w ∧ |Real.log (l w) - Real.log (l' w)| ≤ γ))) →
      |msg d (p []) - msg d (p' [])| ≤ C * (1 / √(k : ℝ) + k * γ + √(stopM d D Bad k []))

theorem treeComparison_iff : TreeComparison ↔ ∃ C : ℝ, 0 < C ∧ TreeCmp C := Iff.rfl

/-! ## Words -/

/-- Every letter of the word is one of the slots at its prefix. -/
def Reach (S : List V → Finset V) (w : List V) : Prop := ∀ a i, (a ++ [i]) <+: w → i ∈ S a

variable {S : List V → Finset V}

theorem reach_nil : Reach S [] := fun a i h => by
  have := h.length_le
  simp at this

theorem reach_concat {w : List V} {i : V} : Reach S (w ++ [i]) ↔ Reach S w ∧ i ∈ S w := by
  constructor
  · exact fun h => ⟨fun a j hj => h a j (hj.trans (List.prefix_append _ _)),
      h w i (List.prefix_refl _)⟩
  · rintro ⟨h1, h2⟩ a j hj
    rcases List.prefix_concat_iff.1 hj with h | h
    · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
      obtain rfl : j = i := by simpa using h'
      exact h2
    · exact h1 a j h

/-! ## Failure probabilities at one step -/

theorem sum_slots_le {E : Env V} (hE : E.OK) (m : ℕ) {p : List V} (h : E.Good p) :
    ∑ i ∈ E.slots p, (1 - E.mass m (i :: p)) ≤ E.d * (1 - E.mass (m + 1) p) := by
  have hd : (0 : ℝ) < E.d := by have := hE.two_le; positivity
  have h5 : E.d * E.mass (m + 1) p = ∑ i ∈ E.slots p, E.mass m (i :: p) := by
    rw [Env.mass, mul_div_cancel₀ _ hd.ne']
  have h6 : ((E.slots p).card : ℝ) ≤ E.d := by exact_mod_cast Env.card_slots_le hE h
  rw [mul_sub, h5, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-! ## Activities -/

section Activity

variable {d : ℕ} {t : ℝ} {lam h : V → ℝ} {F : Finset V}

theorem act_nonneg (hl : ∀ v, 0 ≤ lam v) (v : V) : 0 ≤ fld (freeAct lam (rt t) F) h v := by
  unfold fld freeAct
  split_ifs
  · have := hl v; positivity
  · simp

theorem act_le (hd : 2 ≤ d) (ht : 0 < t) (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d)
    (hh : ∀ v, |h v| ≤ rt t / 2) (v : V) : fld (freeAct lam (rt t) F) h v ≤ lamC d := by
  have hr : 0 ≤ rt t := by unfold rt del; positivity
  unfold fld freeAct
  split_ifs
  · rw [mul_assoc, ← Real.exp_add]
    have h1 : Real.exp (-rt t + h v) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [(abs_le.1 (hh v)).2])
    calc lam v * Real.exp (-rt t + h v) ≤ lam v * 1 := by gcongr; exact hl v
      _ ≤ lamC d := by rw [mul_one]; exact hl' v
  · rw [zero_mul]; exact (lamC_pos hd).le

theorem act_off {v : V} (hv : v ∉ F) : fld (freeAct lam (rt t) F) h v = 0 := by
  simp [fld, freeAct, hv]

/-- The activities at the labels of successful proposals are close to critical. -/
theorem act_log (hd : 2 ≤ d) (ht : 0 < t) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hl' : ∀ v, lam v ≤ lamC d) (hh : ∀ v, |h v| ≤ rt t / 2) {v : V} (hv : v ∈ F)
    (hlow : (1 - del t ^ 160) * lamC d ≤ lam v) :
    0 < fld (freeAct lam (rt t) F) h v ∧
      |Real.log (fld (freeAct lam (rt t) F) h v) - Real.log (lamC d)| ≤ gB t := by
  have hr : 0 ≤ rt t := by unfold rt; positivity
  have hc := lamC_pos hd
  have hg : del t ^ 160 ≤ 1 / 10 := by
    calc del t ^ 160 ≤ del t ^ 1 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; exact h1
  have hg0 : 0 < del t ^ 160 := pow_pos h0 _
  set g := del t ^ 160
  have h2 : 0 < (1 - g) * lamC d := mul_pos (by linarith) hc
  have hlv : 0 < lam v := lt_of_lt_of_le h2 hlow
  have e : fld (freeAct lam (rt t) F) h v = lam v * Real.exp (-rt t + h v) := by
    rw [fld, freeAct, ite_eq_left hv, mul_assoc, ← Real.exp_add]
  rw [e, Real.log_mul hlv.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨by positivity, ?_⟩
  obtain ⟨h3, h4⟩ := abs_le.1 (hh v)
  have h5 : Real.log (lam v) ≤ Real.log (lamC d) := Real.log_le_log hlv (hl' v)
  have h6 : Real.log (1 - g) + Real.log (lamC d) ≤ Real.log (lam v) := by
    rw [← Real.log_mul (by linarith) hc.ne']
    exact Real.log_le_log h2 hlow
  have h7 : -(2 * g) ≤ Real.log (1 - g) := by
    have h8 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - g by linarith)
    refine le_trans ?_ h8
    have h9 : (1 - g)⁻¹ ≤ 1 + 2 * g := by
      rw [inv_le_comm₀ (by linarith) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hgB : gB t = 2 * g + 2 * rt t := rfl
  rw [hgB, abs_le]
  constructor <;> linarith

end Activity

/-! ## The ideal marginals are in range -/

theorem inv_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < 1 / (d : ℝ) := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : (0 : ℝ) < d := by linarith
  positivity

theorem inv_d_le {d : ℕ} (hd : 2 ≤ d) : 1 / (d : ℝ) ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact one_div_le_one_div_of_le two_pos this

theorem inv_d_le_qMax {d : ℕ} (hd : 2 ≤ d) : 1 / (d : ℝ) ≤ qMax d := by
  have h1 := par_fixed (ι := Fin d) (s := univ) (q := fun _ => 1 / (d : ℝ)) hd (by simp)
    fun _ _ => rfl
  rw [← h1]
  exact par_le_qMax hd (lamC_pos hd).le le_rfl fun _ _ =>
    ⟨(inv_d_pos hd).le, (inv_d_le hd).trans (by norm_num)⟩

theorem pT_mem {d : ℕ} (hd : 2 ≤ d) (j : ℕ) : 0 ≤ pT (1 / d) j ∧ pT (1 / d) j ≤ qMax d := by
  refine ⟨pT_nonneg (inv_d_pos hd) (inv_d_le hd) j, ?_⟩
  induction j with
  | zero => exact qMax_nonneg hd
  | succ j ih =>
    have hd0 : 0 < d := by omega
    set i : Fin d := ⟨0, hd0⟩
    rw [← par_step (s := univ) (q := Function.update (fun _ : Fin d => 1 / (d : ℝ)) i
      (pT (1 / d) j)) hd (by simp) (Finset.mem_univ i) (j := j) (by simp)
      fun k _ hk => by simp [Function.update_of_ne hk]]
    refine par_le_qMax hd (lamC_pos hd).le le_rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact ⟨pT_nonneg (inv_d_pos hd) (inv_d_le hd) j, ih.trans (qMax_lt_one hd).le⟩
    · simp only [Function.update_of_ne hk]
      exact ⟨(inv_d_pos hd).le, (inv_d_le hd).trans (by norm_num)⟩

end CriticalMixing.HardCoreUpper.Candidates
