import CriticalMixing.HardCore.Upper.Moderate.Free
import CriticalMixing.HardCore.Upper.Candidates.Embedded
import CriticalMixing.HardCore.Upper.Influence.Walk

/-!
# The loss at an irregular query

`step_loss` is one step of the supermartingale `Z_k ^ 2` for fixed orders. `local_loss` compares the
failure probability of the local test with the loss of squared mass: a failure costs at least `κ`, where
`κ ≤ 1 / d` pays for a chord and `κ ≤ c δ ^ 160 / 2` pays for a small activity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {ℓ : V → ℝ}

/-- The loss of squared mass in `k` steps. -/
def loss (G : SimpleGraph V) (ρ₀ : V → Ord V) (ℓ : V → ℝ) (k : ℕ) (Q : St V) : ℝ :=
  1 - Z G (detOrd ρ₀) ℓ k Q ^ 2

lemma loss_nonneg (hW : WalkContraction) (hS : Sys G d ℓ 1) {Q : St V} (hQ : Nontop G Q) (k : ℕ) :
    0 ≤ loss G ρ₀ ℓ k Q := by
  obtain ⟨h1, -, h3⟩ := (hW V G d ℓ (detOrd ρ₀) hS (isOrd_detOrd ρ₀) Q hQ).2 k
  have h0 : 0 ≤ Z G (detOrd ρ₀) ℓ k Q := Z_nonneg (isOrd_detOrd ρ₀) k Q
  unfold loss
  nlinarith

lemma loss_le_one (k : ℕ) (Q : St V) : loss G ρ₀ ℓ k Q ≤ 1 := by
  unfold loss; nlinarith [sq_nonneg (Z G (detOrd ρ₀) ℓ k Q)]

lemma loss_dead {Q : St V} (h : ¬Live ℓ Q) (k : ℕ) : loss G ρ₀ ℓ k Q = 1 := by
  rw [loss, Z, Zg_dead h, zero_pow two_ne_zero, sub_zero]

/-- One step: each missing slot loses one. -/
lemma step_loss (hW : WalkContraction) (hS : Sys G d ℓ 1) {Q : St V} (hQ : Nontop G Q) (k : ℕ) :
    ((d - (slots G ρ₀ Q).card : ℝ) + ∑ u ∈ slots G ρ₀ Q, loss G ρ₀ ℓ k (ch G ρ₀ Q u)) / d ≤
      loss G ρ₀ ℓ (k + 1) Q := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have h1 := (hW V G d ℓ (detOrd ρ₀) hS (isOrd_detOrd ρ₀) Q hQ).1 (Z G (detOrd ρ₀) ℓ k) 1
  have e1 : Zg G (detOrd ρ₀) ℓ (Z G (detOrd ρ₀) ℓ k) 1 Q = Z G (detOrd ρ₀) ℓ (k + 1) Q := by
    rw [add_comm k 1]; exact (Zg_add _ k 1 Q).symm
  have e2 : (uw G d (detOrd ρ₀) ℓ)^[1] (fun Q' => Z G (detOrd ρ₀) ℓ k Q' ^ 2) Q ≤
      (∑ u ∈ slots G ρ₀ Q, Z G (detOrd ρ₀) ℓ k (ch G ρ₀ Q u) ^ 2) / d := by
    rw [Function.iterate_one, uw, detOrd_sum, slots, Finset.sum_filter]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ?_) hd.le
    by_cases hl : Live ℓ (child G (ρ₀ Q.2) Q u)
    · rw [ite_eq_left hl, ite_eq_left (show u ∉ (ch G ρ₀ Q u).1 from hl.1)]; rfl
    · rw [ite_eq_right hl]; split_ifs <;> positivity
  rw [e1] at h1
  have h2 := h1.trans e2
  rw [le_div_iff₀ hd] at h2
  rw [div_le_iff₀ hd]
  simp only [loss, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Two deleted neighbours leave at most `d - 1` slots. -/
lemma loss_chord (hW : WalkContraction) (hS : Sys G d ℓ 1) {Q : St V} {w w' : V} (hne : w ≠ w')
    (h1 : w ∈ Q.1) (h2 : w' ∈ Q.1) (a1 : G.Adj Q.2 w) (a2 : G.Adj Q.2 w') (k : ℕ) :
    1 / (d : ℝ) ≤ loss G ρ₀ ℓ (k + 1) Q := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  refine le_trans ?_ (step_loss hW hS ⟨w, h1, a1⟩ k)
  have h3 : slots G ρ₀ Q ⊆ ((G.neighborFinset Q.2).erase w).erase w' := fun u hu => by
    rw [mem_slots] at hu
    simp only [mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => hu.2 (h ▸ h2), fun h => hu.2 (h ▸ h1), hu.1⟩
  have h4 := Finset.card_le_card h3
  rw [Finset.card_erase_of_mem (by simpa using ⟨hne.symm, a2⟩),
    Finset.card_erase_of_mem (by simpa using a1), G.card_neighborFinset_eq_degree] at h4
  have h5 := hS.degree_le Q.2
  have h6 := hS.two_le
  have h7 : (slots G ρ₀ Q).card + 1 ≤ d := by omega
  have h8 : ((slots G ρ₀ Q).card : ℝ) + 1 ≤ d := by exact_mod_cast h7
  have h9 : 0 ≤ ∑ u ∈ slots G ρ₀ Q, loss G ρ₀ ℓ k (ch G ρ₀ Q u) :=
    Finset.sum_nonneg fun u hu => loss_nonneg hW hS (nontop_of_mem hu) k
  gcongr
  linarith

/-- The loss at a query of small activity. -/
lemma loss_low (hW : WalkContraction) (hS : Sys G d ℓ 1) {c γ : ℝ}
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c) {Q : St V} (hQ : Nontop G Q)
    (hl : ℓ Q.2 ≤ (1 - γ) * lamC d) (k : ℕ) : c / 2 * γ ≤ loss G ρ₀ ℓ (k + 1) Q := by
  have hlam := lamC_pos hS.two_le
  have h1 := hF (ρ₀ Q.2) Q hQ
  have h2 := h1.deficit
  have h3 := h1.compare
  have h4 : ℓ Q.2 / lamC d ≤ 1 - γ := by rw [div_le_iff₀ hlam]; exact hl
  have h5 : c * γ ≤ c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) := by
    have := sq_nonneg (d * pr G ℓ Q - 1)
    gcongr; linarith
  have h6 : Z G (detOrd ρ₀) ℓ 1 Q ≤
      ∑ u ∈ HardCoreUpper.slots G Q, Kc G ℓ Q (child G (ρ₀ Q.2) Q u) := by
    rw [Z, Zg_succ_slots, detOrd_sum]
    exact Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (Kc_nonneg _ _) (Z_zero_le_one _)
  have h7 : Z G (detOrd ρ₀) ℓ (k + 1) Q ≤ Z G (detOrd ρ₀) ℓ 1 Q := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact ((hW V G d ℓ (detOrd ρ₀) hS (isOrd_detOrd ρ₀) Q hQ).2 (k + 1)).2.1.trans ih
  have h8 : 0 ≤ Z G (detOrd ρ₀) ℓ (k + 1) Q := Z_nonneg (isOrd_detOrd ρ₀) _ Q
  have h9 := ((hW V G d ℓ (detOrd ρ₀) hS (isOrd_detOrd ρ₀) Q hQ).2 (k + 1)).2.2
  unfold loss
  nlinarith

section Test

variable {t κ : ℝ} {lam : V → ℝ} {F : Finset V} {Q : St V}

/-- A query whose label is not allowed by the local test. -/
lemma loss_not_allowed (hW : WalkContraction) (hS : Sys G d ℓ 1) {c : ℝ}
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c)
    (hfree : ∀ v, v ∉ F → ℓ v = 0) (hle : ∀ v, ℓ v ≤ lam v) (hκ1 : κ ≤ 1)
    (hκ2 : κ ≤ c / 2 * del t ^ 160) {Q' : St V} (hQ' : Nontop G Q')
    (h : ¬(Q'.2 ∉ Q'.1 ∧ Q'.2 ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam Q'.2)) (k : ℕ) :
    κ ≤ loss G ρ₀ ℓ (k + 1) Q' := by
  by_cases h1 : Q'.2 ∈ Q'.1
  · rw [loss_dead fun h => h.1 h1]; exact hκ1
  by_cases h2 : Q'.2 ∈ F
  · have h3 : lam Q'.2 < (1 - del t ^ 160) * lamC d := by
      by_contra h3; exact h ⟨h1, h2, not_lt.1 h3⟩
    exact hκ2.trans (loss_low hW hS hF hc hQ' ((hle _).trans h3.le) k)
  · rw [loss_dead fun h => h.2 (hfree _ h2)]; exact hκ1

/-- The failure probability of the test after the stack `y :: p`, at any query with the label `y` whose
deleted set contains `Q.1` and the stack. -/
lemma local_loss_aux (hW : WalkContraction) (hS : Sys G d ℓ 1) {c : ℝ}
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c)
    (hfree : ∀ v, v ∉ F → ℓ v = 0) (hle : ∀ v, ℓ v ≤ lam v) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ2 : κ ≤ c / 2 * del t ^ 160) (hκ3 : κ ≤ 1 / d) (hQ : Nontop G Q) :
    ∀ (n : ℕ) (y : V) (p : List V) (Q' : St V) (k : ℕ), (testEnv G d t lam F Q).Good (y :: p) →
      Q'.2 = y → Q.1 ⊆ Q'.1 → (∀ x ∈ p, x ∈ Q'.1) → Nontop G Q' → n + 2 ≤ k →
      κ * (1 - (testEnv G d t lam F Q).mass n (y :: p)) ≤ loss G ρ₀ ℓ k Q' := by
  set E := testEnv G d t lam F Q with hE
  have hOK : E.OK := testEnv_ok hS.two_le hS.degree_le hQ
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  intro n
  induction n with
  | zero =>
    intro y p Q' k hg _ _ _ hQ' _
    rw [Env.mass, ite_eq_left hg, sub_self, mul_zero]
    exact loss_nonneg hW hS hQ' k
  | succ n ih =>
    intro y p Q' k hg hy hsub hp hQ' hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine le_trans ?_ (step_loss hW hS hQ' k)
    have hterm : ∀ u ∈ slots G ρ₀ Q', κ * (1 - E.mass n (u :: y :: p)) ≤
        loss G ρ₀ ℓ k (ch G ρ₀ Q' u) := by
      intro u hu
      have hu1 := mem_slots.1 hu
      rw [hy] at hu1
      by_cases hgu : E.Good (u :: y :: p)
      · refine ih u (y :: p) _ k hgu rfl (hsub.trans (subset_ch Q' u)) ?_ (nontop_of_mem hu) (by omega)
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [← hy]; exact snd_mem_ch Q' u
        · exact subset_ch Q' u (hp x hx)
      · rw [Env.mass_eq_zero n hgu, sub_zero, mul_one]
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hup : u ∉ y :: p := fun h => by
          rcases List.mem_cons.1 h with h | h
          · exact hu1.1.ne h.symm
          · exact hu1.2 (hp u h)
        by_cases hch : ∀ w ∈ p, ¬G.Adj u w
        · refine loss_not_allowed hW hS hF hc hfree hle hκ1 hκ2 (nontop_of_mem hu) (fun hD => hgu ?_) k
          refine Env.good_cons_iff.2 ⟨hg, hu1.1.symm, hup, hch, ?_⟩
          exact ⟨fun h => hu1.2 (hsub h), hD.2.1, hD.2.2⟩
        · push Not at hch
          obtain ⟨w, hw, hadj⟩ := hch
          refine hκ3.trans (loss_chord hW hS (w := w) (w' := y) ?_ (subset_ch Q' u (hp w hw)) ?_ hadj
            hu1.1.symm k)
          · rintro rfl
            exact (List.nodup_cons.1 hg.1.nodup).1 hw
          · rw [← hy]; exact snd_mem_ch Q' u
    have hsum : ∑ u ∈ slots G ρ₀ Q', E.mass n (u :: y :: p) ≤
        ∑ u ∈ E.slots (y :: p), E.mass n (u :: y :: p) := by
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => Env.mass_nonneg _ _
      have hne := (Finset.mem_filter.1 hu).2
      by_contra hcon
      exact hne (Env.mass_eq_zero n fun hgu => hcon (hgu.mem_slots hOK))
    have hcard : ((slots G ρ₀ Q').card : ℝ) ≤ d := by
      exact_mod_cast card_slots_le hS.degree_le hQ'
    rw [le_div_iff₀ hd, Env.mass, show (E.d : ℝ) = d from rfl]
    have h1 := Finset.sum_le_sum hterm
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h1
    have h2 : κ * (1 - (∑ u ∈ E.slots (y :: p), E.mass n (u :: y :: p)) / d) * d =
        κ * (d - ∑ u ∈ E.slots (y :: p), E.mass n (u :: y :: p)) := by field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hsum hκ0
    nlinarith

/-- **The local loss.** -/
theorem local_loss (hW : WalkContraction) (hS : Sys G d ℓ 1) {c : ℝ}
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) (hc : 0 ≤ c)
    (hfree : ∀ v, v ∉ F → ℓ v = 0) (hle : ∀ v, ℓ v ≤ lam v) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ2 : κ ≤ c / 2 * del t ^ 160) (hκ3 : κ ≤ 1 / d) (hQ : Nontop G Q) {k : ℕ}
    (hk : KB t + 2 ≤ k) : κ * (1 - regMass G d t lam F Q) ≤ loss G ρ₀ ℓ k Q := by
  rw [regMass_eq_mass hS.two_le hS.degree_le hQ]
  by_cases hg : (testEnv G d t lam F Q).Good [Q.2]
  · exact local_loss_aux hW hS hF hc hfree hle hκ0 hκ1 hκ2 hκ3 hQ (KB t) Q.2 [] Q k hg rfl
      (Finset.Subset.refl _) (by simp) hQ hk
  · rw [Env.mass_eq_zero _ hg, sub_zero, mul_one]
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact loss_not_allowed hW hS hF hc hfree hle hκ1 hκ2 hQ
      (fun h => hg (Env.good_singleton.2 ⟨rfl, h⟩)) k

end Test

end CriticalMixing.HardCoreUpper.Moderate
