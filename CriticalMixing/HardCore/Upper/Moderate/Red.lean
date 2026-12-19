import CriticalMixing.HardCore.Upper.Moderate.Score

/-!
# The red score

`red_aux`: on the walks from `Q`, the scores of the red sites are paid by the loss of squared mass of the
first conditional law. The induction is on the number of remaining steps. At the first tested position
where a red site qualifies, `CandidateLemma` bounds its score by the loss, and no other site can score,
because all regular free sets have the same candidates.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t : ℝ} {lam : V → ℝ}

/-- The size conditions for the tests. -/
structure Sz (G : SimpleGraph V) (d : ℕ) (t : ℝ) : Prop where
  two_le : 2 ≤ d
  degree_le : ∀ v, G.degree v ≤ d + 1
  del_pos : 0 < del t
  del_le : del t ≤ 1 / 10
  d_le : (d : ℝ) ≤ (del t)⁻¹ ^ 2

lemma Sz.regular (h : Sz G d t) {F : Finset V} {Q : St V} (hQ : Nontop G Q)
    (hr : Reg G d t lam (2 * del t ^ 220) F Q) : Regular G d t lam F Q :=
  ⟨h.two_le, h.degree_le, h.del_pos, h.del_le, h.d_le, hQ, hr⟩

lemma Sz.RB_le (h : Sz G d t) : RB d t ≤ KB t := by
  have := (Candidates.kB_bounds h.two_le h.del_pos h.del_le h.d_le).1
  omega

/-- Two regular free sets have the same candidates. -/
lemma Sz.cand_eq (h : Sz G d t) {F F' : Finset V} {Q : St V} (hQ : Nontop G Q)
    (h1 : Reg G d t lam (2 * del t ^ 220) F Q) (h2 : Reg G d t lam (2 * del t ^ 220) F' Q) :
    cand G d t F Q = cand G d t F' Q :=
  (h.regular hQ h1).cand_eq_univ.trans (h.regular hQ h2).cand_eq_univ.symm

lemma wS_nonneg (_h0 : 0 ≤ del t) (h1 : del t ≤ 1) (s : Bool) : 0 ≤ wS d t s := by
  unfold wS aa
  have : 0 ≤ 1 - del t := by linarith
  positivity

theorem red_aux {ℓ : V → ℝ} (hW : WalkContraction) (hS : Sys G d ℓ 1) (hsz : Sz G d t)
    (X : V → Bool) (S : Finset V) (Fz : V → Finset V)
    (hobs : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z ∉ Fz z')
    (hloss : ∀ z ∈ S, ∀ Q : St V, Nontop G Q → Reg G d t lam (2 * del t ^ 220) (Fz z) Q →
      z ∈ cand G d t (Fz z) Q → ∀ k, RB d t + 2 ≤ k → wS d t (X z) ≤ loss G ρ₀ ℓ k Q) :
    ∀ (n j : ℕ) (Q : St V), Nontop G Q →
      pavg G ρ₀ d n Q (fun p => ∑ z ∈ S, wS d t (X z) *
        if Tst G ρ₀ d t lam (2 * del t ^ 220) (Fz z) j Q p ∧ Hit G ρ₀ d t (Fz z) j Q p z
          then 1 else 0) ≤ loss G ρ₀ ℓ (n + KB t + 3) Q := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have hw : ∀ s, 0 ≤ wS d t s := wS_nonneg hsz.del_pos.le (by linarith [hsz.del_le])
  intro n
  induction n with
  | zero =>
    intro j Q hQ
    rw [pavg_zero]
    simp only [hit_nil, and_false, ite_false, mul_zero, Finset.sum_const_zero]
    exact loss_nonneg hW hS hQ _
  | succ n ih =>
    intro j Q hQ
    by_cases h : jB t ≤ j ∧ ∃ z ∈ S, Reg G d t lam (2 * del t ^ 220) (Fz z) Q ∧
        z ∈ cand G d t (Fz z) Q
    · obtain ⟨hj, z, hz, hr, hc⟩ := h
      refine le_trans ?_ (hloss z hz Q hQ hr hc (n + 1 + KB t + 3) (by have := hsz.RB_le; omega))
      refine pavg_le_of_le hS.degree_le hQ (hw _) fun p hp => ?_
      have hlen := length_of_mem hp
      rw [Finset.sum_eq_single_of_mem z hz]
      · split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact hw _
      · intro z' hz' hne
        rw [ite_eq_right, mul_zero]
        rintro ⟨h1, -⟩
        have h2 := h1 0 (by omega) (by omega)
        rw [List.take_zero, run_nil] at h2
        rw [hsz.cand_eq hQ hr h2] at hc
        exact hobs z hz z' hz' hne.symm (mem_of_cand hc)
    · have h1 := step_loss (ρ₀ := ρ₀) hW hS hQ (n + KB t + 3)
      rw [show n + 1 + KB t + 3 = n + KB t + 3 + 1 by ring, pavg_succ]
      refine le_trans ?_ h1
      refine div_le_div_of_nonneg_right ?_ hd.le
      have hcard : ((slots G ρ₀ Q).card : ℝ) ≤ d := by
        exact_mod_cast card_slots_le hS.degree_le hQ
      refine le_trans (Finset.sum_le_sum fun u hu => ?_) (le_add_of_nonneg_left (by linarith))
      refine le_trans (pavg_mono fun p _ => ?_) (ih (j + 1) (ch G ρ₀ Q u) (nontop_of_mem hu))
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hw _)
      by_cases h2 : Tst G ρ₀ d t lam (2 * del t ^ 220) (Fz z) j Q (u :: p) ∧
          Hit G ρ₀ d t (Fz z) j Q (u :: p) z
      · rw [ite_eq_left h2, ite_eq_left]
        obtain ⟨h3, h4⟩ := h2
        rw [tst_cons] at h3
        rw [hit_cons] at h4
        refine ⟨h3.2, h4.resolve_left fun h5 => h ⟨h5.1, z, hz, h3.1 h5.1, h5.2⟩⟩
      · rw [ite_eq_right h2]; split_ifs <;> norm_num

/-! ## The conditional law with a field -/

lemma sys_fld (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : ∀ v, 0 ≤ lam v)
    (h1 : ∀ v, lam v ≤ 1 * lamC d) {r : ℝ} (hr : 0 ≤ r) (F : Finset V) {h : V → ℝ}
    (hh : ∀ v, |h v| ≤ r / 2) :
    Sys G d (fld (freeAct lam r F) h) 1 ∧ (∀ v, v ∉ F → fld (freeAct lam r F) h v = 0) ∧
      ∀ v, fld (freeAct lam r F) h v ≤ lam v := by
  have hle : ∀ v, fld (freeAct lam r F) h v ≤ lam v := fun v => by
    unfold fld freeAct
    split_ifs
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_of_le_one_right (h0 v) (Real.exp_le_one_iff.2 ?_)
      have := (abs_le.1 (hh v)).2
      linarith
    · rw [zero_mul]; exact h0 v
  refine ⟨⟨hd, hG, fun v => ?_, fun v => (hle v).trans (h1 v)⟩, fun v hv => ?_, hle⟩
  · unfold fld freeAct
    split_ifs
    · have := h0 v; positivity
    · rw [zero_mul]
  · rw [fld, freeAct, ite_eq_right hv, zero_mul]

/-- The statement of `CandidateLemma` at one time. -/
def CandAt (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (ρ₀ : V → Ord V) : Prop :=
  ∀ (F : Finset V) (Q : St V), Nontop G Q → 1 - 2 * del t ^ 220 ≤ regMass G d t lam F Q →
    ∀ z ∈ cand G d t F Q,
      |occ (hc G (freeAct lam (rt t) F)) z - 1 / (d + 1)| ≤ del t ^ 2 / d ∧
      ∀ (s : Bool) (h : V → ℝ), (∀ v, |h v| ≤ rt t / 2) → ∀ k, RB d t + 2 ≤ k →
        wS d t s ≤
          1 - Z G (detOrd ρ₀) (fld (freeAct lam (rt t) (pinFree G F z s)) h) k Q ^ 2

/-- **The red bound in (8.5).** -/
theorem red_bound (hW : WalkContraction) (hS : Sys G d lam 1) (hsz : Sz G d t) (hr : 0 ≤ rt t)
    (hC : CandAt G d t lam ρ₀) {Q : St V} (hQ : Nontop G Q) (X : V → Bool) {W E B : Finset V}
    (hE : EQ G d (detOrd ρ₀) t (act G lam (rt t) (obs X (W \ B) E)) Q) :
    ∑ z ∈ W \ B, score G ρ₀ d t lam Q (obs X W E) z ≤ 2 * (aa d - 1000 * del t) * al t := by
  obtain ⟨-, h, hh, hZ⟩ := hE
  set S := W \ B with hSdef
  rw [act_eq] at hZ
  obtain ⟨hS', -, -⟩ := sys_fld (G := G) hS.two_le hS.degree_le hS.nonneg hS.le hr
    (Fr G lam (rt t) (obs X S E)) hh
  set ℓ := fld (freeAct lam (rt t) (Fr G lam (rt t) (obs X S E))) h with hℓ
  have hSW : S ⊆ W := Finset.sdiff_subset
  have key := red_aux (ρ₀ := ρ₀) (lam := lam) hW hS' hsz X S
    (fun z => Fr G lam (rt t) (ers (obs X W E) z)) ?_ ?_ (mB t) 0 Q hQ
  · have e : ∑ z ∈ S, score G ρ₀ d t lam Q (obs X W E) z ≤ loss G ρ₀ ℓ (mB t + KB t + 3) Q := by
      refine le_trans (le_of_eq ?_) key
      rw [pavg_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [score, ite_eq_left hQ, pavg_mul, qual]
      congr 2
      cases hX : X z <;> simp [obs, hX, hSW hz]
    refine e.trans ?_
    have h1 : 1 - (aa d - 1000 * del t) * al t < Z G (detOrd ρ₀) ℓ (mB t + KB t + 3) Q := hZ
    have h2 := ((hW V G d ℓ (detOrd ρ₀) hS' (isOrd_detOrd ρ₀) Q hQ).2 (mB t + KB t + 3)).2.2
    have h3 : 0 ≤ Z G (detOrd ρ₀) ℓ (mB t + KB t + 3) Q := Z_nonneg (isOrd_detOrd ρ₀) _ Q
    unfold loss
    nlinarith
  · intro z hz z' hz' hne
    rw [ers_obs]
    exact notMem_Fr (Finset.mem_erase.2 ⟨hne, hSW hz⟩)
  · intro z hz Q' hQ' hreg hcand k hk
    simp only [ers_obs] at hreg hcand
    have hsub : Fr G lam (rt t) (obs X (W.erase z) E) ⊆ Fr G lam (rt t) (obs X (S.erase z) E) :=
      Fr_anti (Finset.erase_subset_erase z hSW)
    have hcand' := cand_mono hsub Q' hcand
    have h1 := (hC _ Q' hQ' (hreg.mono hsub le_rfl) z hcand').2 (X z) h hh k hk
    rw [← Fr_pin hz (mem_of_cand hcand')] at h1
    exact h1

end CriticalMixing.HardCoreUpper.Moderate
