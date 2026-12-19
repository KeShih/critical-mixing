import CriticalMixing.HardCore.Upper.Moderate.Local

/-!
# The scores, and the regular walks

`Tst ε F j Q p`: along the walk `p` from `Q`, which starts at position `j`, every tested position is
regular at tolerance `ε` in the free set `F`. `Hit F j Q p z`: the site `z` is a candidate at a tested
position. `score Q Y z` is the score of the site `z` of the merged record `Y`.

`many_regular` is (8.6): the walks with an irregular tested position have weight at most `loss / κ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t : ℝ} {lam : V → ℝ}

/-- Every tested position of the walk is regular. -/
def Tst (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (ε : ℝ) (F : Finset V)
    (j : ℕ) (Q : St V) (p : List V) : Prop :=
  ∀ i < p.length, jB t ≤ j + i → Reg G d t lam ε F (run G ρ₀ Q (p.take i))

/-- The site `z` is a candidate at a tested position of the walk. -/
def Hit (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (F : Finset V)
    (j : ℕ) (Q : St V) (p : List V) (z : V) : Prop :=
  ∃ i < p.length, jB t ≤ j + i ∧ z ∈ cand G d t F (run G ρ₀ Q (p.take i))

/-- The weight of the walks on which `z` qualifies. -/
def qual (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (ε : ℝ) (F : Finset V)
    (Q : St V) (z : V) : ℝ :=
  pavg G ρ₀ d (mB t) Q fun p =>
    if Tst G ρ₀ d t lam ε F 0 Q p ∧ Hit G ρ₀ d t F 0 Q p z then 1 else 0

/-- The score of `z`: erase its full observation, recompute the free set and run the tests. -/
def score (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (Q : St V) (Y : Rec V)
    (z : V) : ℝ :=
  if Nontop G Q then wS d t (decide (z ∈ Y.O)) *
    qual G ρ₀ d t lam (2 * del t ^ 220) (Fr G lam (rt t) (ers Y z)) Q z else 0

/-- The coefficients of the occupation test. -/
def coef (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (Y : Rec V) (Q : St V)
    (z : V) : ℝ :=
  if Nontop G Q then qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) Y) Q z *
    ((wS d t true - wS d t false) / mB t) else 0

lemma tst_nil {ε : ℝ} {F : Finset V} {j : ℕ} {Q : St V} : Tst G ρ₀ d t lam ε F j Q [] :=
  fun i hi => by simp at hi

lemma hit_nil {F : Finset V} {j : ℕ} {Q : St V} {z : V} : ¬Hit G ρ₀ d t F j Q [] z := by
  rintro ⟨i, hi, -⟩; simp at hi

lemma tst_cons {ε : ℝ} {F : Finset V} {j : ℕ} {Q : St V} {u : V} {p : List V} :
    Tst G ρ₀ d t lam ε F j Q (u :: p) ↔
      (jB t ≤ j → Reg G d t lam ε F Q) ∧ Tst G ρ₀ d t lam ε F (j + 1) (ch G ρ₀ Q u) p := by
  constructor
  · intro h
    refine ⟨fun hj => by simpa using h 0 (by simp) (by simpa using hj), fun i hi hj => ?_⟩
    simpa using h (i + 1) (by simpa using hi) (by omega)
  · rintro ⟨h1, h2⟩ i hi hj
    rcases i with _ | i
    · simpa using h1 (by simpa using hj)
    · simpa using h2 i (by simpa using hi) (by omega)

lemma hit_cons {F : Finset V} {j : ℕ} {Q : St V} {u : V} {p : List V} {z : V} :
    Hit G ρ₀ d t F j Q (u :: p) z ↔
      (jB t ≤ j ∧ z ∈ cand G d t F Q) ∨ Hit G ρ₀ d t F (j + 1) (ch G ρ₀ Q u) p z := by
  constructor
  · rintro ⟨i, hi, hj, hz⟩
    rcases i with _ | i
    · exact Or.inl ⟨by simpa using hj, by simpa using hz⟩
    · exact Or.inr ⟨i, by simpa using hi, by omega, by simpa using hz⟩
  · rintro (⟨hj, hz⟩ | ⟨i, hi, hj, hz⟩)
    · exact ⟨0, by simp, by simpa using hj, by simpa using hz⟩
    · exact ⟨i + 1, by simpa using hi, by omega, by simpa using hz⟩

lemma qual_nonneg {ε : ℝ} {F : Finset V} {Q : St V} {z : V} : 0 ≤ qual G ρ₀ d t lam ε F Q z :=
  pavg_nonneg fun _ _ => by split_ifs <;> norm_num

/-- **The bound (8.6).** If every irregular query loses at least `κ`, most walks are regular. -/
theorem many_regular {ℓ : V → ℝ} (hW : WalkContraction) (hS : Sys G d ℓ 1) {κ ε : ℝ}
    {F : Finset V} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hL : ∀ Q : St V, Nontop G Q → ¬Reg G d t lam ε F Q → ∀ k, KB t + 2 ≤ k →
      κ ≤ loss G ρ₀ ℓ k Q) :
    ∀ (n j : ℕ) (Q : St V), Nontop G Q → 1 - loss G ρ₀ ℓ (n + KB t + 3) Q / κ ≤
      pavg G ρ₀ d n Q fun p => if Tst G ρ₀ d t lam ε F j Q p then 1 else 0 := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  intro n
  induction n with
  | zero =>
    intro j Q hQ
    rw [pavg_zero, ite_eq_left tst_nil]
    have := div_nonneg (loss_nonneg (ρ₀ := ρ₀) hW hS hQ (0 + KB t + 3)) hκ0.le
    linarith
  | succ n ih =>
    intro j Q hQ
    by_cases h : jB t ≤ j → Reg G d t lam ε F Q
    · have h1 := step_loss (ρ₀ := ρ₀) hW hS hQ (n + KB t + 3)
      rw [show n + 1 + KB t + 3 = n + KB t + 3 + 1 by ring, pavg_succ]
      simp only [tst_cons, iff_true_intro h, true_and]
      have h2 := Finset.sum_le_sum fun u (hu : u ∈ slots G ρ₀ Q) =>
        ih (j + 1) (ch G ρ₀ Q u) (nontop_of_mem hu)
      refine le_trans ?_ (div_le_div_of_nonneg_right h2 hd.le)
      rw [le_div_iff₀ hd]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
      rw [div_le_iff₀ hd] at h1
      have hcard : ((slots G ρ₀ Q).card : ℝ) ≤ d := by
        exact_mod_cast card_slots_le hS.degree_le hQ
      have h3 : (d : ℝ) - (slots G ρ₀ Q).card ≤ (d - (slots G ρ₀ Q).card) / κ :=
        le_div_self (by linarith) hκ0 hκ1
      have h4 := div_le_div_of_nonneg_right h1 hκ0.le
      rw [add_div, mul_div_right_comm] at h4
      linarith
    · push Not at h
      have h1 := hL Q hQ h.2 (n + 1 + KB t + 3) (by omega)
      have h2 : 1 ≤ loss G ρ₀ ℓ (n + 1 + KB t + 3) Q / κ := by rwa [le_div_iff₀ hκ0, one_mul]
      exact le_trans (by linarith) (pavg_nonneg fun _ _ => by split_ifs <;> norm_num)

end CriticalMixing.HardCoreUpper.Moderate
