import CriticalMixing.HardCore.Upper.Bridge
import CriticalMixing.HardCore.Upper.Report
import CriticalMixing.Shared.CompareBasic

/-!
# The entropy curve: Lemma 3.1

The total derivative of `F(t) = Frem ν μ t (r t)` combines the two partial derivatives. The report cost
at a site is at most its Bernoulli divergence, and `r' ≤ 3 δ`, so the coefficient is at most `1 + C δ`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Expectations over records -/

theorem recE_mono {ν : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) {t r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hr : 0 ≤ r) {f g : Rec V → ℝ} (h : ∀ X S E, ν X ≠ 0 → f (obs X S E) ≤ g (obs X S E)) :
    recE ν t r f ≤ recE ν t r g := by
  have e0 : 0 ≤ 1 - Real.exp (-r) := by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hr)]
  have e1 : 1 - Real.exp (-r) ≤ 1 := by linarith [Real.exp_pos (-r)]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : ν X = 0
  · rw [hX, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E _ =>
        mul_le_mul_of_nonneg_left (h X S E hX) (bern_nonneg e0 e1 _ _)) (bern_nonneg h0 h1 _ _))
          (hν X)

theorem recE_zero (ν : (V → Bool) → ℝ) (t r : ℝ) : recE ν t r (fun _ => 0) = 0 := by simp [recE]

theorem recE_nonneg {ν : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) {t r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hr : 0 ≤ r) {f : Rec V → ℝ} (h : ∀ X S E, ν X ≠ 0 → 0 ≤ f (obs X S E)) : 0 ≤ recE ν t r f := by
  rw [← recE_zero ν t r]; exact recE_mono hν h0 h1 hr h

/-! ### One record -/

section OneRecord

variable {ν μ : (V → Bool) → ℝ} (hμ : IsLaw μ) (hν : SubLaw μ ν) (r : ℝ)
include hμ hν

theorem post_ac {Y : Rec V} (hm : 0 < mass ν r Y) (X : V → Bool) (h : post μ r Y X = 0) :
    post ν r Y X = 0 := by
  have hmμ : mass μ r Y ≠ 0 := fun h => hm.ne' (mass_abs hμ.nonneg hν.supp r Y h)
  rw [post_eq] at h ⊢
  rw [term_abs hν.supp ((div_eq_zero_iff.1 h).resolve_right hmμ), zero_div]

theorem mass_pos_of_ac {Y : Rec V} (hm : 0 < mass ν r Y) : 0 < mass μ r Y :=
  (mass_nonneg hμ.nonneg r Y).lt_of_ne' fun h => hm.ne' (mass_abs hμ.nonneg hν.supp r Y h)

theorem kl_post_nonneg {Y : Rec V} (hm : 0 < mass ν r Y) : 0 ≤ kl (post ν r Y) (post μ r Y) :=
  Shared.kl_nonneg_of_ac (post_isLaw hν.nonneg hm)
    (post_isLaw hμ.nonneg (mass_pos_of_ac hμ hν r hm)) (post_ac hμ hν r hm)

/-- The report cost lies between zero and the Bernoulli divergence. -/
theorem cost_bounds {Y : Rec V} (hm : 0 < mass ν r Y) (i : V) :
    0 ≤ occ (post ν r Y) i * Real.log (occ (post ν r Y) i / occ (post μ r Y) i) -
        occ (post ν r Y) i + occ (post μ r Y) i ∧
      occ (post ν r Y) i * Real.log (occ (post ν r Y) i / occ (post μ r Y) i) -
        occ (post ν r Y) i + occ (post μ r Y) i ≤
          berKL (occ (post ν r Y) i) (occ (post μ r Y) i) := by
  have hmμ := mass_pos_of_ac hμ hν r hm
  have lν := post_isLaw hν.nonneg hm
  have lμ := post_isLaw hμ.nonneg hmμ
  have q0 : 0 ≤ occ (post ν r Y) i := Shared.marg_nonneg lν i
  have q1 : occ (post ν r Y) i ≤ 1 := Shared.marg_le_one lν i
  have p0 : 0 ≤ occ (post μ r Y) i := Shared.marg_nonneg lμ i
  have p1 : occ (post μ r Y) i ≤ 1 := Shared.marg_le_one lμ i
  have hz : occ (post μ r Y) i = 0 → occ (post ν r Y) i = 0 := fun h => by
    rw [occ_post] at h ⊢
    rw [massOn_abs hμ.nonneg hν.supp r Y i ((div_eq_zero_iff.1 h).resolve_right hmμ.ne'), zero_div]
  have ho : 1 - occ (post μ r Y) i = 0 → 1 - occ (post ν r Y) i = 0 := fun h => by
    have e : ∀ p : (V → Bool) → ℝ, 0 < mass p r Y →
        1 - occ (post p r Y) i = massOff p r Y i / mass p r Y := fun p hp => by
      rw [occ_post, eq_div_iff hp.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp.ne',
        ← massOn_add_massOff p r Y i]
      ring
    rw [e μ hmμ] at h
    rw [e ν hm, massOff_abs hμ.nonneg hν.supp r Y i ((div_eq_zero_iff.1 h).resolve_right hmμ.ne'),
      zero_div]
  have h1 := sub_le_mul_log_div q0 p0 hz
  have h2 := sub_le_mul_log_div (sub_nonneg.2 q1) (sub_nonneg.2 p1) ho
  refine ⟨by linarith, ?_⟩
  simp only [berKL, Shared.bernKL]
  linarith

end OneRecord

/-! ### The scales -/

theorem del_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < del t := by
  have : 1 ≤ 1 - Real.log t := by linarith [Real.log_nonpos h0.le h1]
  unfold del; positivity

theorem del_nonneg (t : ℝ) : 0 ≤ del t := by unfold del; positivity

theorem del_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : del t ≤ 1 := by
  have : 1 ≤ 1 - Real.log t := by linarith [Real.log_nonpos h0 h1]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ this)

theorem rt_nonneg {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ rt t := mul_nonneg h0 (del_nonneg t)

theorem rt_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : rt t ≤ t :=
  mul_le_of_le_one_right h0 (del_le_one h0 h1)

/-- A logarithm is smaller than a power: `t ≤ 4 δ`. -/
theorem le_four_del {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : t ≤ 4 * del t := by
  have hs : 0 < √t := Real.sqrt_pos.2 h0
  have hL : 1 ≤ 1 - Real.log t := by linarith [Real.log_nonpos h0.le h1]
  have h2 : 1 - Real.log t ≤ 2 / √t := by
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    have h4 : Real.log (√t)⁻¹ = -(Real.log t / 2) := by rw [Real.log_inv, Real.log_sqrt h0.le]
    rw [h4] at h3
    have : 2 / √t = 2 * (√t)⁻¹ := by ring
    rw [this]; linarith
  have h5 : (1 - Real.log t) ^ 2 ≤ 4 / t := by
    calc (1 - Real.log t) ^ 2 ≤ (2 / √t) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = 4 / t := by rw [div_pow, Real.sq_sqrt h0.le]; norm_num
  have h6 : 0 < (1 - Real.log t) ^ 2 := by positivity
  rw [del, ← div_eq_mul_inv, le_div_iff₀ h6]
  calc t * (1 - Real.log t) ^ 2 ≤ t * (4 / t) := mul_le_mul_of_nonneg_left h5 h0.le
    _ = 4 := by field_simp

/-- The derivative of `r` lies in `[0, 3 δ]`. -/
theorem hasDerivAt_rt {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ∃ r' : ℝ, HasDerivAt rt r' t ∧ 0 ≤ r' ∧ r' ≤ 3 * del t := by
  have hL : 1 ≤ 1 - Real.log t := by linarith [Real.log_nonpos h0.le h1]
  have hL0 : 1 - Real.log t ≠ 0 := by linarith
  have h := (hasDerivAt_id' t).fun_mul
    ((((Real.hasDerivAt_log h0.ne').const_sub 1).fun_pow 2).fun_inv (pow_ne_zero 2 hL0))
  refine ⟨del t + 2 * del t * (1 - Real.log t)⁻¹, h.congr_deriv ?_, ?_, ?_⟩
  · simp only [del]
    field_simp
    ring
  · have := del_nonneg t
    have : 0 ≤ (1 - Real.log t)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  · have h2 : (1 - Real.log t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    nlinarith [del_nonneg t]

theorem continuousOn_rt {T : ℝ} (hT : T ≤ 1) : ContinuousOn rt (Set.Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    have hz : rt 0 = 0 := by simp [rt]
    rw [ContinuousWithinAt, hz]
    refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs using rt_nonneg hs.1
    · filter_upwards [self_mem_nhdsWithin] with s hs using rt_le hs.1 (hs.2.trans hT)
  · obtain ⟨r', h, _⟩ := hasDerivAt_rt h0 (ht.2.trans hT)
    exact h.continuousAt.continuousWithinAt

/-! ### The curve -/

theorem differentiableAt_bern (S : Finset V) (t : ℝ) :
    DifferentiableAt ℝ (fun s => bern s univ S) t := by
  unfold bern
  refine DifferentiableAt.fun_finsetProd fun v _ => ?_
  by_cases h : v ∈ S
  · simpa only [ite_eq_left h] using (hasDerivAt_id' t).differentiableAt
  · simpa only [ite_eq_right h] using ((hasDerivAt_id' t).const_sub 1).differentiableAt

theorem continuous_recKL {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (S : Finset V) : Continuous fun r => recKL ν μ r S :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_recKL hμ hν hs S r).continuousAt

/-- Without observations the record carries no entropy. -/
theorem recKL_zero {ν μ : (V → Bool) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) : recKL ν μ 0 ∅ = 0 := by
  refine Finset.sum_eq_zero fun O _ => Finset.sum_eq_zero fun R _ => ?_
  by_cases hR : R = ∅
  · subst hR
    have hm : ∀ p : (V → Bool) → ℝ, IsLaw p → mass p 0 ⟨∅, O, ∅⟩ = if O = ∅ then 1 else 0 := by
      intro p hp
      have hl : ∀ X : V → Bool, lik 0 (⟨∅, O, ∅⟩ : Rec V) X = if O = ∅ then 1 else 0 := fun X => by
        by_cases hO : O = ∅
        · have hc : Compat (⟨∅, O, ∅⟩ : Rec V) X :=
            ⟨hO.symm ▸ Finset.filter_empty _, fun v hv => absurd hv (Finset.notMem_empty v)⟩
          rw [lik, ite_eq_left hc, ite_eq_left hO, neg_zero, zero_mul, Real.exp_zero]
        · have hc : ¬Compat (⟨∅, O, ∅⟩ : Rec V) X := fun h =>
            hO (h.1.symm.trans (Finset.filter_empty _))
          rw [lik, ite_eq_right hc, ite_eq_right hO]
      simp only [mass, hl]
      split_ifs <;> simp [hp.sum_eq_one]
    beta_reduce
    rw [hm ν hν, hm μ hμ]
    split_ifs <;> simp
  · have : R.card ≠ 0 := fun h => hR (Finset.card_eq_zero.1 h)
    simp [this]

theorem Frem_zero {ν μ : (V → Bool) → ℝ} (hμ : IsLaw μ) (hν : SubLaw μ ν) :
    Frem ν μ 0 0 = kl ν μ := by
  rw [Frem_eq hμ.nonneg hν.nonneg hν.supp, Finset.sum_eq_zero, sub_zero]
  intro S _
  by_cases hS : S = ∅
  · rw [hS, recKL_zero hμ hν.toIsLaw, mul_zero]
  · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.1 hS
    have h0 : bern 0 univ S = 0 := by
      unfold bern; exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_left hv)
    rw [h0, zero_mul]

/-- The total derivative along a differentiable report parameter. -/
theorem hasDerivAt_Frem {ν μ : (V → Bool) → ℝ} (hμ : IsLaw μ) (hν : SubLaw μ ν) {ρ : ℝ → ℝ}
    {t r' : ℝ} (ht : t ≠ 1) (hρ : HasDerivAt ρ r' t) :
    HasDerivAt (fun s => Frem ν μ s (ρ s))
      (-(recE ν t (ρ t) (fun Y => ∑ i, berKL (occ (post ν (ρ t) Y) i) (occ (post μ (ρ t) Y) i)) /
          (1 - t) +
        r' * recE ν t (ρ t) fun Y => ∑ i, (occ (post ν (ρ t) Y) i *
          Real.log (occ (post ν (ρ t) Y) i / occ (post μ (ρ t) Y) i) -
            occ (post ν (ρ t) Y) i + occ (post μ (ρ t) Y) i))) t := by
  have hs := hν.supp
  simp only [Frem_eq hμ.nonneg hν.nonneg hs]
  have h1 : ∀ S : Finset V, HasDerivAt (fun s => bern s univ S) (deriv (fun s => bern s univ S) t) t :=
    fun S => (differentiableAt_bern S t).hasDerivAt
  have h2 := hasDerivAt_sum_bern (recKL ν μ (ρ t)) ht
  have h3 := (HasDerivAt.fun_sum (u := (univ : Finset (Finset V)))
    fun S _ => (h1 S).mul_const (recKL ν μ (ρ t) S)).unique h2
  refine ((HasDerivAt.fun_sum fun S _ => (h1 S).fun_mul
    ((hasDerivAt_recKL hμ.nonneg hν.nonneg hs S (ρ t)).comp t hρ)).const_sub _).congr_deriv ?_
  simp only [Function.comp_apply, Finset.sum_add_distrib]
  rw [h3, recE_eq, recE_eq]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [recKL_insert hμ.nonneg hν.nonneg hs, Finset.mul_sum, sumOR_sum]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring

/-- **Lemma 3.1.** -/
theorem _root_.CriticalMixing.HardCoreUpper.entropyCurve : EntropyCurve := by
  refine ⟨11, 1 / 5, by norm_num, by norm_num, by norm_num, ?_⟩
  intro V _ _ G d lam ν hS hν'
  have hμ := hc_isLaw G hS.nonneg
  have hν : SubLaw (hc G lam) ν :=
    ⟨hν'.toIsLaw, fun σ h => hν'.supp σ ((hc_eq_zero G hS.nonneg σ).1 h)⟩
  have hm : ∀ r X S E, ν X ≠ 0 → 0 < mass ν r (obs X S E) := fun r X S E h =>
    mass_obs_pos hν.nonneg r h S E
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz : rt 0 = 0 := by simp [rt]
    rw [FF, hz]; exact Frem_zero hμ hν
  · have e : FF G lam ν = fun t => kl ν (hc G lam) -
        ∑ S : Finset V, bern t univ S * recKL ν (hc G lam) (rt t) S :=
      funext fun t => Frem_eq hμ.nonneg hν.nonneg hν.supp t (rt t)
    rw [e]
    refine continuousOn_const.sub (continuousOn_finsetSum _ fun S _ => ContinuousOn.mul ?_ ?_)
    · exact fun t _ => (differentiableAt_bern S t).continuousAt.continuousWithinAt
    · exact (continuous_recKL hμ.nonneg hν.nonneg hν.supp S).comp_continuousOn
        (continuousOn_rt (by norm_num))
  · intro t h0 h1
    rw [FF, Frem]
    refine recE_nonneg hν.nonneg h0 (by linarith) (rt_nonneg h0) ?_
    intro X S E hX
    exact kl_post_nonneg hμ hν (rt t) (hm (rt t) X S E hX)
  · intro t h0 h1
    have ht1 : t ≤ 1 := by linarith
    obtain ⟨r', hr', hr0, hr3⟩ := hasDerivAt_rt h0 ht1
    refine ⟨_, hasDerivAt_Frem hμ hν (by linarith) hr', ?_⟩
    set A := recE ν t (rt t) fun Y => ∑ i, berKL (occ (post ν (rt t) Y) i)
      (occ (post (hc G lam) (rt t) Y) i)
    set B := recE ν t (rt t) fun Y => ∑ i, (occ (post ν (rt t) Y) i *
      Real.log (occ (post ν (rt t) Y) i / occ (post (hc G lam) (rt t) Y) i) -
        occ (post ν (rt t) Y) i + occ (post (hc G lam) (rt t) Y) i)
    have hB0 : 0 ≤ B := recE_nonneg hν.nonneg h0.le ht1 (rt_nonneg h0.le) fun X S E hX =>
      Finset.sum_nonneg fun i _ => (cost_bounds hμ hν (rt t) (hm (rt t) X S E hX) i).1
    have hBA : B ≤ A := recE_mono hν.nonneg h0.le ht1 (rt_nonneg h0.le) fun X S E hX =>
      Finset.sum_le_sum fun i _ => (cost_bounds hμ hν (rt t) (hm (rt t) X S E hX) i).2
    have hA0 := hB0.trans hBA
    have h1t : 0 < 1 - t := by linarith
    have hδ := le_four_del h0 ht1
    have hinv : A / (1 - t) ≤ (1 + 8 * del t) * A := by
      rw [div_le_iff₀ h1t]
      have : 1 ≤ (1 + 8 * del t) * (1 - t) := by nlinarith [del_nonneg t]
      nlinarith
    refine ⟨?_, ?_⟩
    · have : 0 ≤ A / (1 - t) := div_nonneg hA0 h1t.le
      have := mul_nonneg hr0 hB0
      linarith
    · have h2 : r' * B ≤ 3 * del t * A := mul_le_mul hr3 hBA hB0 (by linarith [del_nonneg t])
      rw [neg_neg]
      linarith

end CriticalMixing.HardCoreUpper.Records
