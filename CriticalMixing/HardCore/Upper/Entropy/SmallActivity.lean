import CriticalMixing.HardCore.Upper.Entropy.LocalCost
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 5.3 for small activities

If `D M ≤ 1/4`, where `D` bounds the degrees and `M` the activities, then `D(ξ ‖ π) ≤ C ∑ A_i`.
With `y = a + T y`, `T_{ij} = ℓ_i 1{i ~ j}` and `a_i = A_i(ξ, π)`, the vector
`2 √(8 ℓ_i y_i) + 8 y_i` is a supersolution of the recursion in `Comparison.lean`, and the column sums
of `T` give `∑ y ≤ 2 ∑ a`. This holds under all pinnings, so `PinChain.lean` applies.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The one-site rule of the pinned hard-core model. -/
def rule (G : SimpleGraph V) (ℓ : V → ℝ) (S : Finset V) (τ : V → Bool) (i : V) (σ : V → Bool) : ℝ :=
  if i ∈ S then (if τ i = true then 1 else 0) else if Vac G σ i then ℓ i / (1 + ℓ i) else 0

/-- The dependence matrix. -/
def adjT (G : SimpleGraph V) (ℓ : V → ℝ) (i j : V) : ℝ := if G.Adj i j then ℓ i else 0

variable {G : SimpleGraph V} {ℓ : V → ℝ}

theorem vac_update_self (σ : V → Bool) (i : V) (b : Bool) : Vac G (update σ i b) i ↔ Vac G σ i :=
  forall₂_congr fun j hj => by rw [update_of_ne hj.ne']

theorem vac_update_of_not_adj (σ : V → Bool) {i j : V} (h : ¬G.Adj i j) (b : Bool) :
    Vac G (update σ j b) i ↔ Vac G σ i :=
  forall₂_congr fun k hk => by rw [update_of_ne (by rintro rfl; exact h hk)]

theorem rule_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (S : Finset V) (τ : V → Bool) (i : V) (σ : V → Bool) :
    0 ≤ rule G ℓ S τ i σ := by
  have := hℓ i
  unfold rule; split_ifs <;> positivity

theorem rule_le_one (hℓ : ∀ v, 0 ≤ ℓ v) (S : Finset V) (τ : V → Bool) (i : V) (σ : V → Bool) :
    rule G ℓ S τ i σ ≤ 1 := by
  have := hℓ i
  unfold rule
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · rw [div_le_one (by linarith)]; linarith
  · exact zero_le_one

theorem rule_le (hℓ : ∀ v, 0 ≤ ℓ v) {S : Finset V} (τ : V → Bool) {i : V} (hi : i ∉ S)
    (σ : V → Bool) : rule G ℓ S τ i σ ≤ ℓ i := by
  have := hℓ i
  unfold rule
  rw [ite_eq_right hi]
  split_ifs
  · exact div_le_self this (by linarith)
  · exact this

theorem rule_isRule (hℓ : ∀ v, 0 ≤ ℓ v) (S : Finset V) (τ : V → Bool) (i : V) :
    IsRule i (rule G ℓ S τ i) (adjT G ℓ i) where
  nonneg := rule_nonneg hℓ S τ i
  le_one := rule_le_one hℓ S τ i
  insens σ b := by unfold rule; simp only [vac_update_self]
  lip σ j _ := by
    have h := hℓ i
    by_cases hi : i ∈ S
    · simp only [rule, ite_eq_left hi, sub_self, abs_zero]
      unfold adjT; split_ifs <;> [exact h; exact le_rfl]
    by_cases hj : G.Adj i j
    · have h1 := rule_nonneg (G := G) hℓ S τ i (update σ j true)
      have h2 := rule_nonneg (G := G) hℓ S τ i (update σ j false)
      have h3 := rule_le (G := G) hℓ τ hi (update σ j true)
      have h4 := rule_le (G := G) hℓ τ hi (update σ j false)
      rw [adjT, ite_eq_left hj, abs_le]
      constructor <;> linarith
    · simp only [rule, ite_eq_right hi, vac_update_of_not_adj σ hj, sub_self, abs_zero, adjT, ite_eq_right hj,
        le_refl]

theorem rule_cond (hℓ : ∀ v, 0 ≤ ℓ v) (S : Finset V) (τ : V → Bool) (i : V) :
    Cond (pinW (hcW G ℓ) S τ) i (rule G ℓ S τ i) := by
  intro σ
  by_cases hi : i ∈ S
  · have hz : ∀ b, b ≠ τ i → pinW (hcW G ℓ) S τ (update σ i b) = 0 := by
      intro b hb
      rw [pinW, ite_eq_right]
      intro h
      exact hb (by simpa using h i hi)
    by_cases ht : τ i = true
    · rw [hz false (by simp [ht])]; simp [rule, hi, ht]
    · rw [hz true (fun h => ht h.symm)]; simp [rule, hi, ht]
  · have hp : ∀ b, (∀ j ∈ S, update σ i b j = τ j) ↔ ∀ j ∈ S, σ j = τ j := fun b =>
      forall₂_congr fun j hj => by rw [update_of_ne (by rintro rfl; exact hi hj)]
    unfold pinW
    simp only [hp]
    by_cases h : ∀ j ∈ S, σ j = τ j
    · simp only [ite_eq_left h]
      have := hℓ i
      rw [ent_hcW_update_true, rule, ite_eq_right hi]
      split_ifs
      · field_simp; ring
      · ring
    · simp only [ite_eq_right h, add_zero, mul_zero]

theorem cond_gibbs {w : (V → Bool) → ℝ} {i : V} {c : (V → Bool) → ℝ} (h : Cond w i c) :
    Cond (gibbs w) i c := by
  intro σ
  simp only [gibbs]
  rw [← add_div, ← mul_div_assoc, ← h σ]

/-- The vector `2 √(8 ℓ y) + 8 y` is a supersolution. -/
theorem super_bound (hℓ : ∀ v, 0 ≤ ℓ v) {a y : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i)
    (hnb : ∀ i, ∑ j, adjT G ℓ i j * ℓ j ≤ ℓ i / 4)
    (he : ∀ i, y i = a i + ∑ j, adjT G ℓ i j * y j) {i : V} {l : ℝ}
    (hl : l ≤ √(8 * ℓ i * a i) + 8 * a i) :
    l + ∑ j, adjT G ℓ i j * (2 * √(8 * ℓ j * y j) + 8 * y j) ≤
      2 * √(8 * ℓ i * y i) + 8 * y i := by
  have hT : ∀ j, 0 ≤ adjT G ℓ i j := fun j => by
    unfold adjT; split_ifs <;> [exact hℓ i; exact le_rfl]
  have h0 := hℓ i
  have hs0 : 0 ≤ ∑ j, adjT G ℓ i j * y j := Finset.sum_nonneg fun j _ => mul_nonneg (hT j) (hy j)
  have h1 : ∑ j, adjT G ℓ i j * √(8 * ℓ j * y j) ≤ √(8 * ℓ i * y i) / 2 := by
    have e : ∀ j, adjT G ℓ i j * √(8 * ℓ j * y j) =
        √(8 * (adjT G ℓ i j * ℓ j)) * √(adjT G ℓ i j * y j) := fun j => by
      have := hℓ j
      have := hT j
      rw [← Real.sqrt_mul (by positivity),
        show 8 * (adjT G ℓ i j * ℓ j) * (adjT G ℓ i j * y j) =
          adjT G ℓ i j ^ 2 * (8 * ℓ j * y j) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq this]
    simp only [e]
    refine (Real.sum_sqrt_mul_sqrt_le univ
      (fun j => mul_nonneg (by norm_num) (mul_nonneg (hT j) (hℓ j)))
      fun j => mul_nonneg (hT j) (hy j)).trans ?_
    rw [← Finset.mul_sum]
    have h2 : √(8 * ℓ i * y i) / 2 = √(2 * ℓ i * y i) := by
      rw [show 8 * ℓ i * y i = 2 ^ 2 * (2 * ℓ i * y i) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]; ring
    rw [h2, ← Real.sqrt_mul (by
      have := Finset.sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (hT j) (hℓ j)
      positivity)]
    refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ hs0 (by positivity))
    · linarith [hnb i]
    · linarith [he i, ha i]
  have h3 : √(8 * ℓ i * a i) ≤ √(8 * ℓ i * y i) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [he i]) (by positivity))
  have e2 : ∑ j, adjT G ℓ i j * (2 * √(8 * ℓ j * y j) + 8 * y j) =
      2 * ∑ j, adjT G ℓ i j * √(8 * ℓ j * y j) + 8 * ∑ j, adjT G ℓ i j * y j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2]
  linarith [he i]

/-- From a mean discrepancy to a marginal divergence. -/
theorem bernKL_le_of_disc {q p l y a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 4)
    (hp : l / 2 ≤ p) (hpl : p ≤ l) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hz : |q - p| ≤ 2 * √(8 * l * y) + 8 * y)
    (hs : ∀ s, 0 ≤ s → q * s - l * (Real.exp s - 1) ≤ a) : berKL q p ≤ 342 * y + 5 * a := by
  have hp0 : 0 < p := by linarith
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  rcases le_or_gt (Real.exp 2 * l) q with h | h
  · obtain ⟨h1, h2⟩ := large_bound hq1 (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hp0 hl (by linarith) hpl h
    have h3 := hs _ h2
    have h4 : Real.log (1 / (1 / 2)) ≤ 1 := by
      rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have h5 : 0 ≤ Real.log (1 / (1 / 2)) := Real.log_nonneg (by norm_num)
    have h6 : berKL q p ≤ (4 + Real.log (1 / (1 / 2))) * a :=
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h1).trans
        (mul_le_mul_of_nonneg_left h3 (by linarith))
    nlinarith
  · have hz8 : |q - p| ≤ 8 * l := by
      rw [abs_le]; constructor <;> nlinarith
    have hsq : (q - p) ^ 2 ≤ 128 * l * y := by
      rw [← sq_abs]
      have h0 := abs_nonneg (q - p)
      rcases le_total (2 * √(8 * l * y)) (8 * y) with h1 | h1
      · nlinarith [mul_le_mul hz8 (by linarith : |q - p| ≤ 16 * y) h0 (by positivity)]
      · have h2 : |q - p| ≤ 4 * √(8 * l * y) := by linarith
        have h3 := Real.sq_sqrt (show 0 ≤ 8 * l * y by positivity)
        calc |q - p| ^ 2 ≤ (4 * √(8 * l * y)) ^ 2 := by gcongr
          _ = 128 * l * y := by rw [mul_pow, h3]; ring
    have h1 := bernKL_le_chi hq0 hq1 hp0 (by linarith : p < 1)
    have h2 : (q - p) ^ 2 / (p * (1 - p)) ≤ 342 * y := by
      have h3 : 3 / 8 * l ≤ p * (1 - p) := by nlinarith
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hy]
    linarith

section Pinned

variable {D : ℕ} {M : ℝ} {S : Finset V} {τ : V → Bool} {ξ : (V → Bool) → ℝ}

/-- The marginal of a free site without occupied pinned neighbours is at least `ℓ / 2`. -/
theorem half_le_occ (hℓ : ∀ v, 0 ≤ ℓ v) (hnb : ∀ i, ∑ j ∈ G.neighborFinset i, ℓ j ≤ 1 / 4)
    (hw : IsWeight (pinW (hcW G ℓ) S τ)) {i : V} (hi : i ∉ S) (hl : ℓ i ≤ 1 / 4)
    (hv : ∀ j, G.Adj i j → j ∈ S → τ j = false) :
    ℓ i / 2 ≤ occ (gibbs (pinW (hcW G ℓ) S τ)) i := by
  set π := gibbs (pinW (hcW G ℓ) S τ) with hπd
  have hπ : IsLaw π := hw.gibbs_law.toIsLaw
  have hc : ∀ j, occ π j = mean π (rule G ℓ S τ j) := fun j =>
    (cond_gibbs (rule_cond hℓ S τ j)).occ_eq (rule_isRule hℓ S τ j).insens
  have hj : ∀ j ∈ G.neighborFinset i, occ π j ≤ ℓ j := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    rw [hc]
    by_cases hjS : j ∈ S
    · have e : rule G ℓ S τ j = fun _ => 0 := by
        funext σ; simp [rule, hjS, hv j hj hjS]
      rw [e, Shared.mean_const hπ]; exact hℓ j
    · have := Shared.mean_mono hπ (g := fun _ => ℓ j) (rule_le (G := G) hℓ τ hjS)
      rwa [Shared.mean_const hπ] at this
  have h0 := hℓ i
  have hlow : ∀ σ, ℓ i / (1 + ℓ i) * (1 - ∑ j ∈ G.neighborFinset i, Shared.occ σ j) ≤
      rule G ℓ S τ i σ := by
    intro σ
    have hf : 0 ≤ ℓ i / (1 + ℓ i) := by positivity
    rw [rule, ite_eq_right hi]
    split_ifs with h
    · have : 0 ≤ ∑ j ∈ G.neighborFinset i, Shared.occ σ j :=
        Finset.sum_nonneg fun j _ => Shared.occ_nonneg σ j
      exact mul_le_of_le_one_right hf (by linarith)
    · unfold Vac at h
      push Not at h
      obtain ⟨j, hj, hσ⟩ := h
      have h1 := Finset.single_le_sum (f := fun j => Shared.occ σ j)
        (fun j _ => Shared.occ_nonneg σ j) ((G.mem_neighborFinset i j).2 hj)
      have h2 : Shared.occ σ j = 1 := by simp [Shared.occ] at hσ ⊢; exact hσ
      simp only [h2] at h1
      exact mul_nonpos_of_nonneg_of_nonpos hf (by linarith)
  have h1 := Shared.mean_mono hπ hlow
  rw [Shared.mean_mul_left, Shared.mean_sub, Shared.mean_const hπ, Shared.mean_sum, ← hc] at h1
  have h2 : ∑ j ∈ G.neighborFinset i, mean π (fun σ => Shared.occ σ j) ≤ 1 / 4 :=
    (Finset.sum_le_sum hj).trans (hnb i)
  refine le_trans ?_ h1
  have h3 : 2 / 3 * ℓ i ≤ ℓ i / (1 + ℓ i) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  nlinarith

/-- The marginal divergences are controlled by the one-site costs, under any pinning. -/
theorem sum_marginal_le (hℓ : ∀ v, 0 ≤ ℓ v) (hM : ∀ v, ℓ v ≤ M) (hD1 : 1 ≤ D)
    (hdeg : ∀ v, G.degree v ≤ D) (hDM : D * M ≤ 1 / 4) (hw : IsWeight (pinW (hcW G ℓ) S τ))
    (hξ : SuppLaw (pinW (hcW G ℓ) S τ) ξ) :
    ∑ i ∈ Sᶜ, berKL (occ ξ i) (occ (gibbs (pinW (hcW G ℓ) S τ)) i) ≤
      689 * diss (pinW (hcW G ℓ) S τ) ξ := by
  set w := pinW (hcW G ℓ) S τ with hwd
  set a : V → ℝ := siteEnt w ξ
  have ha : ∀ i, 0 ≤ a i := siteEnt_nonneg hw hξ
  have hT : ∀ i j, 0 ≤ adjT G ℓ i j := fun i j => by
    unfold adjT; split_ifs <;> [exact hℓ i; exact le_rfl]
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hrowsum : ∀ i (f : V → ℝ), ∑ j, adjT G ℓ i j * f j =
      ℓ i * ∑ j ∈ G.neighborFinset i, f j := by
    intro i f
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
    · exact Finset.sum_congr rfl fun j hj => by
        rw [adjT, ite_eq_left ((G.mem_neighborFinset i j).1 hj)]
    · intro j _ hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rw [adjT, ite_eq_right hj, zero_mul]
  have hcard : ∀ i, (G.degree i : ℝ) ≤ D := fun i => by exact_mod_cast hdeg i
  by_cases hV : Nonempty V
  swap
  · have : Sᶜ = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => hV ⟨i⟩
    rw [this, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (diss_nonneg hw hξ)
  obtain ⟨v₀⟩ := hV
  have hM0 : 0 ≤ M := (hℓ v₀).trans (hM v₀)
  have hM4 : M ≤ 1 / 4 := by nlinarith
  have hnb : ∀ i, ∑ j ∈ G.neighborFinset i, ℓ j ≤ 1 / 4 := by
    intro i
    calc ∑ j ∈ G.neighborFinset i, ℓ j ≤ ∑ _j ∈ G.neighborFinset i, M :=
          Finset.sum_le_sum fun j _ => hM j
      _ = G.degree i * M := by simp
      _ ≤ D * M := mul_le_mul_of_nonneg_right (hcard i) hM0
      _ ≤ 1 / 4 := hDM
  have hrow : ∀ i, ∑ j, adjT G ℓ i j ≤ 1 / 2 := by
    intro i
    have := hrowsum i fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      at this
    rw [this]
    nlinarith [mul_le_mul (hM i) (hcard i) (Nat.cast_nonneg _) hM0]
  have hcol : ∀ j, ∑ i, adjT G ℓ i j ≤ 1 / 4 := by
    intro j
    have e : ∑ i, adjT G ℓ i j = ∑ i ∈ G.neighborFinset j, ℓ i := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset j))]
      · exact Finset.sum_congr rfl fun i hi => by
          rw [adjT, ite_eq_left ((G.mem_neighborFinset j i).1 hi).symm]
      · intro i _ hi
        rw [SimpleGraph.mem_neighborFinset] at hi
        rw [adjT, ite_eq_right fun h => hi h.symm]
    rw [e]; exact hnb j
  obtain ⟨y, hy0, hy, hysum⟩ := exists_neumann hT hcol ha
  set c := rule G ℓ S τ
  have hcond : ∀ i, Cond w i (c i) := rule_cond hℓ S τ
  have hl : ∀ i, locDist ξ i (c i) ≤ √(8 * ℓ i * a i) + 8 * a i := by
    intro i
    by_cases hi : i ∈ S
    · have e : locDist ξ i (c i) = 0 := by
        rw [locDist, Finset.sum_eq_zero, zero_div]
        intro σ _
        rw [abs_eq_zero, sub_eq_zero]
        have h1 := hcond i σ
        by_cases ht : τ i = true
        · have e1 : c i σ = 1 := by simp [c, rule, hi, ht]
          rw [e1, one_mul] at h1 ⊢
          rw [hξ.supp (update σ i false) (by linarith), add_zero]
        · have e1 : c i σ = 0 := by simp [c, rule, hi, ht]
          rw [e1, zero_mul] at h1 ⊢
          exact hξ.supp _ h1
      rw [e]; have := ha i; positivity
    · exact locDist_le hw.nonneg hξ (hcond i) (rule_nonneg hℓ S τ i) (rule_le_one hℓ S τ i) (hℓ i)
        (rule_le hℓ τ hi)
  have hest : Est ξ (gibbs w) fun i => 2 * √(8 * ℓ i * y i) + 8 * y i := by
    refine est_of_super hξ.toIsLaw hw.gibbs_law.toIsLaw (c := c) (T := adjT G ℓ)
      (l := fun i => locDist ξ i (c i)) (rule_isRule hℓ S τ) hT hrow
      (fun i f => (cond_gibbs (hcond i)).mean_heat (rule_isRule hℓ S τ i).insens f)
      (fun i f δ hf => mean_sub_heat_le (rule_isRule hℓ S τ i).insens hf)
      (fun i => by have := hy0 i; positivity) fun i => ?_
    refine super_bound hℓ ha hy0 (fun i => ?_) hy (hl i)
    rw [hrowsum i ℓ]
    have := mul_le_mul_of_nonneg_left (hnb i) (hℓ i)
    linarith
  have hsite : ∀ i ∈ Sᶜ, berKL (occ ξ i) (occ (gibbs w) i) ≤ 342 * y i + 5 * a i := by
    intro i hi
    rw [Finset.mem_compl] at hi
    have hacw : ∀ σ, gibbs w σ = 0 → ξ σ = 0 := fun σ h => hξ.supp σ ((gibbs_eq_zero hw).1 h)
    have hz : occ (gibbs w) i = 0 → berKL (occ ξ i) (occ (gibbs w) i) ≤ 342 * y i + 5 * a i := by
      intro h
      rw [h, occ_ac hw.gibbs_law.toIsLaw hacw i h]
      have e : berKL 0 0 = 0 := bernKL_self 0
      rw [e]; have := hy0 i; have := ha i; positivity
    have hocc : occ (gibbs w) i = mean (gibbs w) (c i) :=
      (cond_gibbs (hcond i)).occ_eq (rule_isRule hℓ S τ i).insens
    have hle : occ (gibbs w) i ≤ ℓ i := by
      rw [hocc]
      have := Shared.mean_mono hw.gibbs_law.toIsLaw (g := fun _ => ℓ i) (rule_le (G := G) hℓ τ hi)
      rwa [Shared.mean_const hw.gibbs_law.toIsLaw] at this
    rcases (hℓ i).eq_or_lt with h0 | h0
    · exact hz (le_antisymm (by rw [h0]; exact hle) (ent_occ_nonneg hw.gibbs_law.toIsLaw i))
    by_cases hv : ∀ j, G.Adj i j → j ∈ S → τ j = false
    · exact bernKL_le_of_disc (ent_occ_nonneg hξ.toIsLaw i) (Shared.marg_le_one hξ.toIsLaw i) h0
        ((hM i).trans hM4) (half_le_occ hℓ hnb hw hi ((hM i).trans hM4) hv) hle (hy0 i) (ha i)
        (hest.occ i) fun s hs => le_siteEnt hw.nonneg hξ (hcond i) (rule_nonneg hℓ S τ i)
          (rule_le_one hℓ S τ i) (rule_le hℓ τ hi) hs
    · push Not at hv
      obtain ⟨j, hj, hjS, hτ⟩ := hv
      refine hz ?_
      rw [hocc]
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases hσ : w σ = 0
      · rw [(gibbs_eq_zero hw).2 hσ, zero_mul]
      have h1 : σ j = τ j := by
        by_contra h
        exact hσ (by rw [hwd, pinW, ite_eq_right fun h' => h (h' j hjS)])
      have h2 : ¬Vac G σ i := fun h => hτ (h1 ▸ h j hj)
      simp [c, rule, hi, h2]
  calc _ ≤ ∑ i ∈ Sᶜ, (342 * y i + 5 * a i) := Finset.sum_le_sum hsite
    _ ≤ ∑ i, (342 * y i + 5 * a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
          have := hy0 i; have := ha i; positivity
    _ = 342 * ∑ i, y i + 5 * ∑ i, a i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 689 * ∑ i, a i := by linarith

end Pinned

/-- **Lemma 5.3 for small activities**, with an absolute constant. -/
theorem smallDissipation (G : SimpleGraph V) {ℓ : V → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v) {D : ℕ} {M : ℝ}
    (hM : ∀ v, ℓ v ≤ M) (hD1 : 1 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hDM : D * M ≤ 1 / 4)
    {ξ : (V → Bool) → ℝ} (hξ : SubLaw (hcW G ℓ) ξ) :
    kl ξ (hc G ℓ) ≤ 689 * diss (hcW G ℓ) ξ :=
  kl_le_of_marginals ⟨hcW_nonneg G hℓ, sum_hcW_pos G hℓ⟩ (by norm_num)
    (fun _ _ _ hw hξ' => sum_marginal_le hℓ hM hD1 hdeg hDM hw hξ') ⟨hξ.toIsLaw, hξ.supp⟩

end CriticalMixing.HardCoreUpper
