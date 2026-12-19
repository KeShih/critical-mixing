import CriticalMixing.Core.Entropy
import CriticalMixing.HardCore.Upper.Entropy.Scalar
import CriticalMixing.HardCore.Upper.Entropy.Site

/-!
# From marginal entropies to the entropy, by pinning sites one at a time

`kl_le_of_pinned`: if `∑ D(ξ_i ‖ π_i) ≤ C ∑ A_i(ξ, π)` for every pinning of a model, then
`D(ξ ‖ π) ≤ C ∑ A_i(ξ, π)`. This replaces the integration over uniform reveal times in the paper. The
chain rule at a free site `i` gives `D ≤ D(ξ_i ‖ π_i) + C (A - A_i)` by induction, and one averages
over the free sites.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight with the sites of `S` pinned to the values of `τ`. -/
def pinW (w : (V → Bool) → ℝ) (S : Finset V) (τ : V → Bool) : (V → Bool) → ℝ := fun σ =>
  if ∀ i ∈ S, σ i = τ i then w σ else 0

/-- The restriction to the configurations with value `b` at `i`. -/
def res (i : V) (b : Bool) (w : (V → Bool) → ℝ) : (V → Bool) → ℝ := fun σ =>
  if σ i = b then w σ else 0

theorem pinW_insert (w : (V → Bool) → ℝ) {S : Finset V} (τ : V → Bool) {i : V} (hi : i ∉ S)
    (b : Bool) : pinW w (insert i S) (update τ i b) = res i b (pinW w S τ) := by
  funext σ
  have e : (∀ j ∈ insert i S, σ j = update τ i b j) ↔ σ i = b ∧ ∀ j ∈ S, σ j = τ j := by
    rw [Finset.forall_mem_insert, update_self]
    refine and_congr Iff.rfl (forall₂_congr fun j hj => ?_)
    rw [update_of_ne (by rintro rfl; exact hi hj)]
  unfold pinW res
  simp only [e]
  by_cases h1 : σ i = b
  · simp only [h1, true_and, ite_true]
  · simp only [h1, false_and, ite_false]

theorem pinW_empty (w : (V → Bool) → ℝ) (τ : V → Bool) : pinW w ∅ τ = w := by
  funext σ; simp [pinW]

theorem pinW_nonneg {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (S : Finset V) (τ σ : V → Bool) :
    0 ≤ pinW w S τ σ := by
  unfold pinW; split_ifs <;> [exact hw σ; exact le_rfl]

theorem upd_eq_zero {w ν : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (hν : SuppLaw w ν) (v : V)
    {σ : V → Bool} (h : upd w v ν σ = 0) : ν σ = 0 := by
  by_contra h0
  have h1 := fiber_pos hν.nonneg v h0
  have hw0 : w σ ≠ 0 := fun h2 => h0 (hν.supp σ h2)
  have h2 := fiber_pos hw v hw0
  have h3 : 0 < w σ := (hw σ).lt_of_ne (Ne.symm hw0)
  have : 0 < upd w v ν σ := mul_pos h1 (div_pos h3 h2)
  exact this.ne' h

theorem siteEnt_nonneg {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) (v : V) :
    0 ≤ siteEnt w ν v :=
  kl_nonneg hν.toIsLaw (hν.upd hw v).toIsLaw fun _ h => upd_eq_zero hw.nonneg hν v h

theorem diss_nonneg {w ν : (V → Bool) → ℝ} (hw : IsWeight w) (hν : SuppLaw w ν) :
    0 ≤ diss w ν := Finset.sum_nonneg fun v _ => siteEnt_nonneg hw hν v

/-- An update at a pinned site changes nothing. -/
theorem siteEnt_pin {w ν : (V → Bool) → ℝ} {S : Finset V} {τ : V → Bool}
    (hν : SuppLaw (pinW w S τ) ν) {i : V} (hi : i ∈ S) : siteEnt (pinW w S τ) ν i = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h0 : ν σ = 0
  · rw [h0, zero_mul]
  have hw0 : pinW w S τ σ ≠ 0 := fun h => h0 (hν.supp σ h)
  have hσ : ∀ j ∈ S, σ j = τ j := by
    by_contra h; exact hw0 (by rw [pinW, ite_eq_right h])
  have hz : pinW w S τ (update σ i (!σ i)) = 0 := by
    rw [pinW, ite_eq_right]
    intro h
    have := h i hi
    rw [update_self, ← hσ i hi] at this
    simp at this
  have sum2 : ∀ f : (V → Bool) → ℝ, f (update σ i (!σ i)) = 0 → ∑ b, f (update σ i b) = f σ := by
    intro f hf
    have e : f σ = f (update σ i (σ i)) := by rw [update_eq_self]
    rw [Fintype.sum_bool, e]
    cases h : σ i <;> simp [h] at hf <;> simp [hf]
  rw [upd, sum2 _ (hν.supp _ hz), sum2 _ hz, div_self hw0, mul_one, div_self h0, Real.log_one,
    mul_zero]

/-- The mass of the configurations with value `b` at `i`. -/
def bmass (p : (V → Bool) → ℝ) (i : V) (b : Bool) : ℝ := ∑ σ, res i b p σ

theorem res_nonneg {p : (V → Bool) → ℝ} (hp : ∀ σ, 0 ≤ p σ) (i : V) (b : Bool) (σ : V → Bool) :
    0 ≤ res i b p σ := by unfold res; split_ifs <;> [exact hp σ; exact le_rfl]

theorem le_bmass {p : (V → Bool) → ℝ} (hp : ∀ σ, 0 ≤ p σ) (i : V) (σ : V → Bool) :
    p σ ≤ bmass p i (σ i) := by
  have := Finset.single_le_sum (f := res i (σ i) p) (fun τ _ => res_nonneg hp i _ τ) (mem_univ σ)
  simp only [res, ite_true] at this
  exact this

theorem sum_res (i : V) (f : (V → Bool) → ℝ) : ∑ b, ∑ σ, res i b f σ = ∑ σ, f σ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [res]

theorem bmass_true (p : (V → Bool) → ℝ) (i : V) : bmass p i true = occ p i := by
  rw [occ_eq_sum]; rfl

theorem bmass_false {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) :
    bmass p i false = 1 - occ p i := by
  have := sum_res i p
  rw [Fintype.sum_bool, hp.sum_eq_one] at this
  rw [← bmass_true]; unfold bmass; linarith

/-- The law conditioned on the value `b` at `i`. -/
def condLaw (ξ : (V → Bool) → ℝ) (i : V) (b : Bool) : (V → Bool) → ℝ := fun σ =>
  res i b ξ σ / bmass ξ i b

theorem condLaw_supp {w ξ : (V → Bool) → ℝ} (hξ : SuppLaw w ξ) {i : V} {b : Bool}
    (hm : bmass ξ i b ≠ 0) : SuppLaw (res i b w) (condLaw ξ i b) where
  nonneg σ := div_nonneg (res_nonneg hξ.nonneg i b σ)
    (Finset.sum_nonneg fun τ _ => res_nonneg hξ.nonneg i b τ)
  sum_eq_one := by
    simp only [condLaw, ← Finset.sum_div]; exact div_self hm
  supp σ h := by
    unfold condLaw res at *
    by_cases h1 : σ i = b
    · rw [ite_eq_left h1] at h ⊢; rw [hξ.supp σ h, zero_div]
    · rw [ite_eq_right h1, zero_div]

/-- **The chain rule at one site.** -/
theorem kl_chain {w ξ : (V → Bool) → ℝ} (hw : IsWeight w) (hξ : SuppLaw w ξ) (i : V) :
    kl ξ (gibbs w) = berKL (occ ξ i) (occ (gibbs w) i) +
      ∑ b, bmass ξ i b * kl (condLaw ξ i b) (gibbs (res i b w)) := by
  set W := ∑ σ, w σ with hW
  have hW0 : 0 < W := hw.pos
  have hg : ∀ b, bmass (gibbs w) i b = bmass w i b / W := by
    intro b
    simp only [bmass, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold res gibbs; split_ifs <;> simp [hW]
  have key : ∀ σ, ξ σ * Real.log (ξ σ / gibbs w σ) =
      ξ σ * Real.log (bmass ξ i (σ i) / bmass (gibbs w) i (σ i)) +
        ξ σ * Real.log ((ξ σ / bmass ξ i (σ i)) / (w σ / bmass w i (σ i))) := by
    intro σ
    rcases (hξ.nonneg σ).eq_or_lt with h0 | h0
    · simp [← h0]
    have hwσ : 0 < w σ := (hw.nonneg σ).lt_of_ne fun h => h0.ne' (hξ.supp σ h.symm)
    have h1 : 0 < bmass ξ i (σ i) := h0.trans_le (le_bmass hξ.nonneg i σ)
    have h2 : 0 < bmass w i (σ i) := hwσ.trans_le (le_bmass hw.nonneg i σ)
    rw [← mul_add, hg, ← Real.log_mul (by positivity) (by positivity)]
    congr 2
    rw [gibbs, ← hW]; field_simp
  rw [kl, Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_add_distrib]
  congr 1
  · rw [← sum_res i, Fintype.sum_bool]
    have e : ∀ b, ∑ σ, res i b (fun σ => ξ σ * Real.log (bmass ξ i (σ i) /
        bmass (gibbs w) i (σ i))) σ =
        bmass ξ i b * Real.log (bmass ξ i b / bmass (gibbs w) i b) := by
      intro b
      conv_rhs => rw [bmass, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : σ i = b
      · have e1 : res i b ξ σ = ξ σ := ite_eq_left h
        rw [e1]; simp only [res, h, ite_true]; rfl
      · simp only [res, ite_eq_right h, zero_mul]
    rw [e, e, bmass_true, bmass_true, bmass_false hξ.toIsLaw, bmass_false hw.gibbs_law.toIsLaw]
    rfl
  · rw [← sum_res i]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [kl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ i = b
    · by_cases hm : bmass ξ i b = 0
      · have : ξ σ = 0 := le_antisymm (by simpa [h, hm] using le_bmass hξ.nonneg i σ) (hξ.nonneg σ)
        simp [res, hm, this]
      · simp only [res, condLaw, gibbs, h]
        rw [← mul_assoc, mul_div_cancel₀ _ hm]
        rfl
    · simp [res, condLaw, h]

/-- The one-site cost at `j ≠ i` after conditioning on the value at `i`. -/
theorem siteEnt_cond {w ξ : (V → Bool) → ℝ} {i j : V} (hij : j ≠ i) {b : Bool}
    (hm : bmass ξ i b ≠ 0) :
    bmass ξ i b * siteEnt (res i b w) (condLaw ξ i b) j =
      ∑ σ, res i b (fun σ => ξ σ * Real.log (ξ σ / upd w j ξ σ)) σ := by
  rw [siteEnt, kl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ i = b
  · have hu : ∀ b', update σ j b' i = b := fun b' => by rw [update_of_ne (Ne.symm hij), h]
    have e1 : upd (res i b w) j (condLaw ξ i b) σ = upd w j ξ σ / bmass ξ i b := by
      simp only [upd, condLaw, res, hu, ite_true, ite_eq_left h, ← Finset.sum_div]; ring
    rw [e1]
    simp only [condLaw, res, ite_eq_left h]
    rw [div_div_div_cancel_right₀ hm, ← mul_assoc, mul_div_cancel₀ _ hm]
  · simp [condLaw, res, h]

/-- The induction step at the site `i`. -/
theorem kl_le_step {w ξ : (V → Bool) → ℝ} {C : ℝ} (hw : IsWeight w)
    (hξ : SuppLaw w ξ) (i : V)
    (h0 : ∀ b, bmass ξ i b ≠ 0 → siteEnt (res i b w) (condLaw ξ i b) i = 0)
    (h : ∀ b, bmass ξ i b ≠ 0 →
      kl (condLaw ξ i b) (gibbs (res i b w)) ≤ C * diss (res i b w) (condLaw ξ i b)) :
    kl ξ (gibbs w) ≤ berKL (occ ξ i) (occ (gibbs w) i) + C * (diss w ξ - siteEnt w ξ i) := by
  rw [kl_chain hw hξ i]
  refine add_le_add_right ?_ _
  have e : diss w ξ - siteEnt w ξ i = ∑ b, ∑ j ∈ univ.erase i,
      ∑ σ, res i b (fun σ => ξ σ * Real.log (ξ σ / upd w j ξ σ)) σ := by
    rw [diss, ← Finset.add_sum_erase univ _ (mem_univ i), add_sub_cancel_left, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (sum_res i _).symm
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hm : bmass ξ i b = 0
  · have hz : ∀ σ, σ i = b → ξ σ = 0 := fun σ hσ =>
      le_antisymm (by simpa [hσ, hm] using le_bmass hξ.nonneg i σ) (hξ.nonneg σ)
    rw [hm, zero_mul]
    refine le_of_eq ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases h1 : σ i = b
    · simp only [res, ite_eq_left h1, hz σ h1, zero_mul]
    · simp only [res, ite_eq_right h1]
  · have hm0 : 0 ≤ bmass ξ i b := Finset.sum_nonneg fun τ _ => res_nonneg hξ.nonneg i b τ
    have h1 := mul_le_mul_of_nonneg_left (h b hm) hm0
    have h2 : bmass ξ i b * diss (res i b w) (condLaw ξ i b) = ∑ j ∈ univ.erase i,
        ∑ σ, res i b (fun σ => ξ σ * Real.log (ξ σ / upd w j ξ σ)) σ := by
      rw [diss, ← Finset.add_sum_erase univ _ (mem_univ i), h0 b hm, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => siteEnt_cond (Finset.ne_of_mem_erase hj) hm
    rw [← h2]; linarith

theorem kl_pin_univ {w ξ : (V → Bool) → ℝ} {τ : V → Bool} (hw : IsWeight (pinW w univ τ))
    (hξ : SuppLaw (pinW w univ τ) ξ) : kl ξ (gibbs (pinW w univ τ)) = 0 := by
  have hz : ∀ p : (V → Bool) → ℝ, SuppLaw (pinW w univ τ) p → ∀ σ, σ ≠ τ → p σ = 0 := by
    intro p hp σ hσ
    refine hp.supp σ ?_
    rw [pinW, ite_eq_right]
    exact fun h => hσ (funext fun i => h i (mem_univ i))
  have h1 : ∀ p : (V → Bool) → ℝ, SuppLaw (pinW w univ τ) p → p τ = 1 := by
    intro p hp
    rw [← hp.sum_eq_one]
    exact (Finset.sum_eq_single τ (fun σ _ h => hz p hp σ h)
      fun h => absurd (mem_univ τ) h).symm
  rw [kl, Finset.sum_eq_single τ (fun σ _ h => by rw [hz ξ hξ σ h, zero_mul])
    fun h => absurd (mem_univ τ) h, h1 ξ hξ, h1 _ hw.gibbs_law]
  simp

/-- **Marginal bounds under all pinnings give the entropy bound.** -/
theorem kl_le_of_pinned {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ S τ ξ, IsWeight (pinW w S τ) → SuppLaw (pinW w S τ) ξ →
      ∑ i ∈ Sᶜ, berKL (occ ξ i) (occ (gibbs (pinW w S τ)) i) ≤ C * diss (pinW w S τ) ξ) :
    ∀ (n : ℕ) S τ ξ, Sᶜ.card = n → IsWeight (pinW w S τ) → SuppLaw (pinW w S τ) ξ →
      kl ξ (gibbs (pinW w S τ)) ≤ C * diss (pinW w S τ) ξ := by
  intro n
  induction n with
  | zero =>
    intro S τ ξ hS hp hξ
    have : S = univ := by rwa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hS
    subst this
    rw [kl_pin_univ hp hξ]
    exact mul_nonneg hC (diss_nonneg hp hξ)
  | succ n ih =>
    intro S τ ξ hS hp hξ
    set A := diss (pinW w S τ) ξ with hA
    have step : ∀ i ∈ Sᶜ, kl ξ (gibbs (pinW w S τ)) ≤
        berKL (occ ξ i) (occ (gibbs (pinW w S τ)) i) + C * (A - siteEnt (pinW w S τ) ξ i) := by
      intro i hi
      rw [Finset.mem_compl] at hi
      have hcard : (insert i S)ᶜ.card = n := by
        rw [Finset.card_compl, Finset.card_insert_of_notMem hi]
        rw [Finset.card_compl] at hS
        omega
      have hw' : ∀ b, bmass ξ i b ≠ 0 → IsWeight (pinW w (insert i S) (update τ i b)) := by
        intro b hm
        refine ⟨pinW_nonneg hw _ _, ?_⟩
        rw [pinW_insert w τ hi b]
        refine (Finset.sum_nonneg fun σ _ => res_nonneg (pinW_nonneg hw S τ) i b σ).lt_of_ne ?_
        intro h
        refine hm (Finset.sum_eq_zero fun σ _ => ?_)
        have := (Finset.sum_eq_zero_iff_of_nonneg
          fun σ _ => res_nonneg (pinW_nonneg hw S τ) i b σ).1 h.symm σ (mem_univ σ)
        unfold res at this ⊢
        split_ifs at this ⊢
        · exact hξ.supp σ this
        · rfl
      refine kl_le_step hp hξ i (fun b hm => ?_) fun b hm => ?_
      · have h1 := condLaw_supp hξ hm
        rw [← pinW_insert w τ hi b] at h1 ⊢
        exact siteEnt_pin h1 (Finset.mem_insert_self i S)
      · have h1 := condLaw_supp hξ hm
        rw [← pinW_insert w τ hi b] at h1 ⊢
        exact ih _ _ _ hcard (hw' b hm) h1
    have h1 := Finset.sum_le_sum step
    rw [Finset.sum_const, hS, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, hS] at h1
    have h2 : ∑ i ∈ Sᶜ, siteEnt (pinW w S τ) ξ i = A := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      exact siteEnt_pin hξ (by simpa using hi)
    have h3 := H S τ ξ hp hξ
    rw [h2] at h1
    simp only [nsmul_eq_mul] at h1
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hn
    have e : C * (((n + 1 : ℕ) : ℝ) * A - A) = ((n + 1 : ℕ) : ℝ) * (C * A) - C * A := by ring
    rw [e] at h1
    linarith

/-- The same without pinned sites. -/
theorem kl_le_of_marginals {w : (V → Bool) → ℝ} (hw : IsWeight w) {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ S τ ξ, IsWeight (pinW w S τ) → SuppLaw (pinW w S τ) ξ →
      ∑ i ∈ Sᶜ, berKL (occ ξ i) (occ (gibbs (pinW w S τ)) i) ≤ C * diss (pinW w S τ) ξ)
    {ξ : (V → Bool) → ℝ} (hξ : SuppLaw w ξ) : kl ξ (gibbs w) ≤ C * diss w ξ := by
  have h := kl_le_of_pinned hw.nonneg hC H _ ∅ (fun _ => false) ξ rfl
  rw [pinW_empty] at h
  exact h hw hξ

end CriticalMixing.HardCoreUpper
