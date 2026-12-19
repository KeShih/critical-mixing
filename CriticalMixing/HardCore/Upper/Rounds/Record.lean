import CriticalMixing.HardCore.Upper.Rounds.Costly
import CriticalMixing.HardCore.Upper.Rounds.Prefix

/-!
# One record in Proposition 7.4

`bw` are the weights `b_i = z_i² / λ_i` on the free sites whose probability grows by at most the factor
`L`. `bad_le` reduces the cost of the exceptional rows to the weighted sum over the exceptional queries.
`core_split` is (7.9), and `row_split` separates the costly queries from the others.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight `b_i`. -/
def bw (G : SimpleGraph V) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r L : ℝ) (Y : Rec V) (i : V) : ℝ :=
  if act G lam r Y i ≠ 0 ∧ occ (post ν r Y) i ≤ L * occ (post (hc G lam) r Y) i then
    disc ν (hc G lam) r Y i ^ 2 / lam i else 0

theorem bw_nonneg {G : SimpleGraph V} {lam : V → ℝ} (hl : ∀ v, 0 ≤ lam v) (ν : (V → Bool) → ℝ)
    (r L : ℝ) (Y : Rec V) (i : V) : 0 ≤ bw G lam ν r L Y i := by
  unfold bw
  split_ifs
  · exact div_nonneg (sq_nonneg _) (hl i)
  · exact le_rfl

/-- Data of one record of positive probability, in the form used below. -/
structure RecData (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r L CL : ℝ)
    (Y : Rec V) : Prop where
  free : ∀ i, act G lam r Y i ≠ 0 → occ (post (hc G lam) r Y) i ≤ act G lam r Y i
  large : ∑ i with act G lam r Y i ≠ 0 ∧ L * occ (post (hc G lam) r Y) i < occ (post ν r Y) i,
    berKL (occ (post ν r Y) i) (occ (post (hc G lam) r Y) i) ≤
      CL * kl (post ν r Y) (post (hc G lam) r Y)

theorem recData (hB : PosteriorBridge) (hL : LargeMarginals) (hM : MarginalBounds) :
    ∃ L CL : ℝ, 2 < L ∧ 0 < CL ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r : ℝ), Sys G d lam 1 → SubLaw (hcW G lam) ν →
      0 ≤ r → ∀ Y, Good ν Y → RecData G d lam ν r L CL Y := by
  obtain ⟨L, CL, hL2, hCL, hL⟩ := hL
  obtain ⟨c, _, hcp, _, hM⟩ := hM
  refine ⟨L, CL, hL2, hCL, ?_⟩
  intro V _ _ G d lam ν r hS hν hr Y hY
  obtain ⟨X, S, E, hX, hYe⟩ := hY
  have hbr := hB V G d lam ν r hS hν hr X S E hX
  rw [← hYe] at hbr
  obtain ⟨-, hsub, hkl, hfree, -, -, -⟩ := hbr
  have hSℓ : Sys G d (act G lam r Y) (Real.exp (-r)) := act_sys hS r Y
  have hS1 : Sys G d (act G lam r Y) 1 := sys_mono hSℓ (Real.exp_le_one_iff.2 (by linarith))
  have hSe := sys_mono hS1 (Real.one_le_exp zero_le_one)
  have hlaw := hc_isLaw G hSℓ.nonneg
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [(hfree i hi).1]
    exact (hM V G d _ hSe i).2.1
  · have h := hL V G d _ _ hS1 hsub
    rw [hkl] at h
    refine le_trans ?_ h
    have e : ∀ i ∈ univ.filter (fun i => act G lam r Y i ≠ 0 ∧
        L * occ (post (hc G lam) r Y) i < occ (post ν r Y) i),
        berKL (occ (post ν r Y) i) (occ (post (hc G lam) r Y) i) ≤
          berKL (occ (freeLaw Y (post ν r Y)) i) (occ (hc G (act G lam r Y)) i) +
            |occ (freeLaw Y (post ν r Y)) i - occ (hc G (act G lam r Y)) i| := by
      intro i hi
      obtain ⟨h1, h2⟩ := hfree i (Finset.mem_filter.1 hi).2.1
      rw [← h1, ← h2]
      exact le_add_of_nonneg_right (abs_nonneg _)
    refine (Finset.sum_le_sum e).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro i hi
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      obtain ⟨h3, h4⟩ := hfree i h1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [← h3, ← h4]; exact h2⟩
    · intro i hi _
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := occ_mem hlaw i
      have h3 := occ_mem hsub.toIsLaw i
      have h5 := (hM V G d _ hSe i).2.2.2.2
      refine add_nonneg ?_ (abs_nonneg _)
      rcases h2.1.eq_or_lt with h0 | h0
      · -- a vacant site stays vacant
        exfalso
        have hz : occ (freeLaw Y (post ν r Y)) i = 0 := by
          rw [occ_eq_sum] at h0 ⊢
          have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => by
            split_ifs <;> [exact hlaw.nonneg σ; exact le_rfl]).1 h0.symm
          refine Finset.sum_eq_zero fun σ hσ => ?_
          have h7 := h6 σ hσ
          split_ifs with h8
          · rw [ite_eq_left h8] at h7
            exact hsub.supp σ ((hc_eq_zero G hSℓ.nonneg σ).1 h7)
          · rfl
        rw [hz, ← h0, mul_zero] at h1
        exact lt_irrefl _ h1
      · exact chi_nonneg h3.1 h3.2 h0 (by linarith)

section OneRecord

variable {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} {ν : (V → Bool) → ℝ} {r L CL B C c₁ : ℝ}
  {Y : Rec V}

/-- The discrepancy is at most `L λ_i` where `b_i` is not cut off. -/
theorem disc_le (hS : Sys G d lam 1) (hν : IsLaw ν) (hr : 0 ≤ r) (hL : 2 < L) (hY : Good ν Y)
    (hR : RecData G d lam ν r L CL Y) (hμs : ∀ X, hc G lam X = 0 → ν X = 0) {i : V}
    (hi : act G lam r Y i ≠ 0)
    (hq : occ (post ν r Y) i ≤ L * occ (post (hc G lam) r Y) i) :
    0 < lam i ∧ |disc ν (hc G lam) r Y i| ≤ L * lam i := by
  have h1 := hR.free i hi
  have h2 := act_le hS hr Y i
  have h3 : 0 < act G lam r Y i := ((act_sys hS r Y).nonneg i).lt_of_ne (Ne.symm hi)
  have hp := occ_mem (post_isLaw (r := r) (hc_isLaw G hS.nonneg).nonneg (good_mono hμs hY)) i
  have hq0 := occ_mem (post_isLaw (r := r) hν.nonneg hY) i
  have hl : 0 < lam i := h3.trans_le h2
  have h4 : L * occ (post (hc G lam) r Y) i ≤ L * lam i :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
  have h5 : occ (post (hc G lam) r Y) i ≤ L * lam i := by
    have : lam i ≤ L * lam i := le_mul_of_one_le_left hl.le (by linarith)
    linarith
  refine ⟨hl, abs_le.2 ⟨?_, ?_⟩⟩ <;> unfold disc <;> linarith [hp.1, hq0.1]

/-- **Reduction to the exceptional queries.** -/
theorem bad_le {Ω : V → Ord V → ℝ} {t : ℝ} (hΩ : IsOrd Ω) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d lam 1) (hν : IsLaw ν) (hr : 0 < r) (hr1 : r ≤ 1) (hc₁ : 0 < c₁) (hY : Good ν Y)
    (hμs : ∀ X, hc G lam X = 0 → ν X = 0) (hR : RecData G d lam ν r L CL Y)
    (hF : PostFacts G lam ν r B C c₁ Y) :
    ∑ i with act G lam r Y i ≠ 0 ∧ BadRow G d Ω t (act G lam r Y) i,
        berKL (occ (post ν r Y) i) (occ (post (hc G lam) r Y) i) ≤
      CL * kl (post ν r Y) (post (hc G lam) r Y) + 3 / c₁ * (del t)⁻¹ ^ 24 *
        ∑ i, bw G lam ν r L Y i *
          prefSum G d Ω t (fun Q => if EQ G d Ω t (act G lam r Y) Q then 1 else 0) i := by
  have hd := del_pos h0 h1
  have hμ := post_isLaw (r := r) (hc_isLaw G hS.nonneg).nonneg (good_mono hμs hY)
  have hξ := post_isLaw (r := r) hν.nonneg hY
  set e : St V → ℝ := fun Q => if EQ G d Ω t (act G lam r Y) Q then 1 else 0 with he
  have he0 : ∀ Q, 0 ≤ e Q := fun Q => by rw [he]; dsimp only; split_ifs <;> norm_num
  have hpr : ∀ i, 0 ≤ prefSum G d Ω t e i := prefSum_nonneg hΩ he0
  have hp01 : ∀ i, act G lam r Y i ≠ 0 → 0 < occ (post (hc G lam) r Y) i ∧
      occ (post (hc G lam) r Y) i < 1 := by
    intro i hi
    have h3 : 0 < act G lam r Y i := ((act_sys hS r Y).nonneg i).lt_of_ne (Ne.symm hi)
    have h4 : 0 < var1 (post (hc G lam) r Y) i := (mul_pos hc₁ h3).trans_le (hF.le_var i)
    have h5 := occ_mem hμ i
    unfold var1 at h4
    constructor
    · exact h5.1.lt_of_ne fun h => by rw [← h, zero_mul] at h4; exact lt_irrefl _ h4
    · exact h5.2.lt_of_ne fun h => by rw [h, sub_self, mul_zero] at h4; exact lt_irrefl _ h4
  refine le_trans ?_ (add_le_add hR.large le_rfl)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlast : 0 ≤ 3 / c₁ * (del t)⁻¹ ^ 24 * (bw G lam ν r L Y i * prefSum G d Ω t e i) :=
    mul_nonneg (by positivity) (mul_nonneg (bw_nonneg hS.nonneg ν r L Y i) (hpr i))
  by_cases hi : act G lam r Y i ≠ 0
  swap
  · rw [ite_eq_right fun h => hi h.1, ite_eq_right fun h => hi h.1, zero_add]; exact hlast
  obtain ⟨p0, p1⟩ := hp01 i hi
  have hq := occ_mem hξ i
  by_cases hbad : BadRow G d Ω t (act G lam r Y) i
  swap
  · rw [ite_eq_right fun h => hbad h.2]
    refine add_nonneg ?_ hlast
    split_ifs
    · exact chi_nonneg hq.1 hq.2 p0 p1
    · exact le_rfl
  rw [ite_eq_left ⟨hi, hbad⟩]
  by_cases hlg : L * occ (post (hc G lam) r Y) i < occ (post ν r Y) i
  · rw [ite_eq_left ⟨hi, hlg⟩]; exact le_add_of_nonneg_right hlast
  · rw [ite_eq_right fun h => hlg h.2, zero_add]
    have h3 : 0 < act G lam r Y i := ((act_sys hS r Y).nonneg i).lt_of_ne (Ne.symm hi)
    have hl : 0 < lam i := h3.trans_le (act_le hS hr.le Y i)
    have hact : lam i / 3 ≤ act G lam r Y i := by
      rcases act_cases G lam r Y i with h | h
      · exact absurd h hi
      · rw [h, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hl.le
        rw [Real.exp_neg]
        refine inv_anti₀ (Real.exp_pos r) ?_
        have h4 := Real.exp_one_lt_d9
        have h5 := Real.exp_le_exp.2 hr1
        linarith
    have hone : 1 ≤ (del t)⁻¹ ^ 24 * prefSum G d Ω t e i := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact hbad.le
    have hbwi : bw G lam ν r L Y i = disc ν (hc G lam) r Y i ^ 2 / lam i :=
      ite_eq_left ⟨hi, not_lt.1 hlg⟩
    calc berKL (occ (post ν r Y) i) (occ (post (hc G lam) r Y) i) ≤
          disc ν (hc G lam) r Y i ^ 2 / var1 (post (hc G lam) r Y) i := chi_le hq.1 hq.2 p0 p1
      _ ≤ disc ν (hc G lam) r Y i ^ 2 / (c₁ * (lam i / 3)) := by
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          exact (mul_le_mul_of_nonneg_left hact hc₁.le).trans (hF.le_var i)
      _ = 3 / c₁ * bw G lam ν r L Y i * 1 := by rw [hbwi]; field_simp
      _ ≤ 3 / c₁ * bw G lam ν r L Y i * ((del t)⁻¹ ^ 24 * prefSum G d Ω t e i) :=
          mul_le_mul_of_nonneg_left hone
            (mul_nonneg (by positivity) (bw_nonneg hS.nonneg ν r L Y i))
      _ = _ := by ring

theorem fresh_abs_le (hν : IsLaw ν) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hY : Good ν Y)
    (f : (V → Bool) → Finset V → ℝ) :
    |fresh ν r θ Y f| ≤ fresh ν r θ Y fun X B => |f X B| := by
  refine abs_le.2 ⟨?_, fresh_mono hν.nonneg h0 h1 hY fun X _ B _ => le_abs_self _⟩
  have h := fresh_mul ν r θ Y (-1) fun X B => |f X B|
  rw [neg_one_mul] at h
  rw [← h]
  exact fresh_mono hν.nonneg h0 h1 hY fun X _ B _ => by
    rw [neg_one_mul]; exact neg_abs_le _

/-- **The split (7.9)** at one site and one query that is not costly. -/
theorem core_split (hν : IsLaw ν) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hY : Good ν Y)
    {w z u v τ : ℝ} (hw : 0 < w) (hL : 0 ≤ L) (s b : (V → Bool) → Finset V → ℝ)
    (P : (V → Bool) → Finset V → Prop)
    (hz : z = u + v + fresh ν r θ Y fun X B => s X B + b X B) (hzL : |z| ≤ L * w)
    (hτ : fresh ν r θ Y (fun X B => if P X B then 1 else 0) ≤ τ) :
    z ^ 2 / w ≤ 2 * L * (|v| + fresh ν r θ Y fun X B => |b X B|) +
      3 * (u ^ 2 / w + τ * fresh ν r θ Y fun X B => s X B ^ 2 / w) +
      3 * fresh ν r θ Y fun X B => s X B ^ 2 / w * if ¬P X B then 1 else 0 := by
  set s₁ := fresh ν r θ Y fun X B => s X B * if P X B then 1 else 0 with hs₁
  set s₂ := fresh ν r θ Y fun X B => s X B * if ¬P X B then 1 else 0 with hs₂
  have e1 : fresh ν r θ Y (fun X B => s X B + b X B) = s₁ + s₂ + fresh ν r θ Y b := by
    have h := fresh_add ν r θ Y (fun X B => s X B * if P X B then 1 else 0)
      fun X B => s X B * if ¬P X B then 1 else 0
    have h' : fresh ν r θ Y s = s₁ + s₂ := by
      rw [hs₁, hs₂, ← h]
      congr 1
      funext X B
      by_cases h : P X B <;> simp [h]
    rw [← h']
    exact fresh_add ν r θ Y s b
  have e2 : ∀ f : (V → Bool) → Finset V → ℝ,
      fresh ν r θ Y (fun X B => f X B / w) = fresh ν r θ Y f / w := by
    intro f
    have := fresh_mul ν r θ Y w⁻¹ f
    rw [div_eq_inv_mul, ← this]
    congr 1
    funext X B
    rw [div_eq_inv_mul]
  have hsq : 0 ≤ fresh ν r θ Y fun X B => s X B ^ 2 :=
    fresh_nonneg hν.nonneg h0 h1 hY fun X _ B _ => sq_nonneg _
  have k1 : s₁ ^ 2 ≤ τ * fresh ν r θ Y fun X B => s X B ^ 2 := by
    refine (fresh_mul_sq_le hν.nonneg h0 h1 hY s fun X B => if P X B then 1 else 0).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hτ) hsq
    congr 1
    funext X B
    split_ifs <;> norm_num
  have k2 : s₂ ^ 2 ≤ fresh ν r θ Y fun X B => s X B ^ 2 * if ¬P X B then 1 else 0 := by
    have := fresh_mul_sq_le (r := r) hν.nonneg h0 h1 hY
      (fun X B => s X B * if ¬P X B then 1 else 0) fun _ _ => 1
    simp only [mul_one, one_pow, fresh_const hν.nonneg hY] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    funext X B
    by_cases h : P X B <;> simp [h]
  have h3 := split_sq (u := u) (s₁ := s₁) (s₂ := s₂) (a := v + fresh ν r θ Y b) hw
    (by rw [hz, e1]; ring) hzL
  have k3 : |v + fresh ν r θ Y b| ≤ |v| + fresh ν r θ Y fun X B => |b X B| :=
    (abs_add_le _ _).trans (add_le_add le_rfl (fresh_abs_le hν h0 h1 hY b))
  have k4 : fresh ν r θ Y (fun X B => s X B ^ 2 / w * if ¬P X B then 1 else 0) =
      fresh ν r θ Y (fun X B => s X B ^ 2 * if ¬P X B then 1 else 0) / w := by
    rw [← e2]
    congr 1
    funext X B
    ring
  rw [k4, e2 fun X B => s X B ^ 2]
  have k5 := div_le_div_of_nonneg_right k1 hw.le
  have k6 := div_le_div_of_nonneg_right k2 hw.le
  have k7 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * L)
  rw [mul_div_assoc] at k5
  linarith

end OneRecord

/-- Separating the costly queries in the weighted sums. -/
theorem row_split {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ} {t P : ℝ} (hΩ : IsOrd Ω)
    (hP : ∀ i, ∑ Q, pw G d Ω t i Q ≤ P) (E Cs : St V → Prop) (b H : V → ℝ) (N : V → St V → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hH : ∀ i, 0 ≤ H i) (hN : ∀ i Q, 0 ≤ N i Q)
    (h : ∀ i Q, Nontop G Q → E Q → ¬Cs Q → b i ≤ H i + N i Q) :
    ∑ i, b i * prefSum G d Ω t (fun Q => if E Q then 1 else 0) i ≤
      ∑ i, b i * prefSum G d Ω t (fun Q => if Cs Q then 1 else 0) i + P * ∑ i, H i +
        ∑ i, ∑ Q, pw G d Ω t i Q * N i Q := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : P * H i ≥ ∑ Q, pw G d Ω t i Q * H i := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hP i) (hH i)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl h1) le_rfl)
  rw [prefSum_eq, prefSum_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Q _ => ?_
  by_cases hQ : Nontop G Q
  swap
  · rw [pw_eq_zero i hQ]; simp
  have hw := pw_nonneg (G := G) (d := d) (t := t) hΩ i Q
  have key : b i * (if E Q then 1 else 0) ≤ b i * (if Cs Q then 1 else 0) + H i + N i Q := by
    by_cases hE : E Q
    · by_cases hC : Cs Q
      · rw [ite_eq_left hE, ite_eq_left hC]; linarith [hH i, hN i Q]
      · rw [ite_eq_left hE, ite_eq_right hC]; linarith [h i Q hQ hE hC]
    · rw [ite_eq_right hE, mul_zero]
      have : 0 ≤ b i * (if Cs Q then (1 : ℝ) else 0) :=
        mul_nonneg (hb i) (by split_ifs <;> norm_num)
      linarith [hH i, hN i Q]
  have := mul_le_mul_of_nonneg_left key hw
  linarith

end CriticalMixing.HardCoreUpper.Rounds
