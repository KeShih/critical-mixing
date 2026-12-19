import CriticalMixing.HardCore.Upper.Recursion.Tree

/-!
# Nonlinear tilts

`nonlinearTilt : NonlinearTilt` is Lemma 4.2(ii). The tilted law is not a hard-core law. Its conditional
laws given vacancies satisfy the recursion `po_recursion` with effective activities within a factor
`e^{±b}` of the original ones. The largest change `M` of a nontop message satisfies
`M ≤ Δ + 3 b` with `Δ² (1 + c M²) ≤ M²`, hence `M ≤ C b^{1/3}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

/-! ## Scalar steps -/

/-- The fixed point inequality for the largest change of a message. -/
theorem cubic_bound {c M Δ β : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (h1 : M ≤ 3 * β ^ 3 + Δ) (h2 : Δ ^ 2 * (1 + c * M ^ 2) ≤ M ^ 2) : M ≤ (6 + 24 / c) * β := by
  set K := 6 + 24 / c with hK
  have hK1 : 1 ≤ K := by have : 0 < 24 / c := by positivity
                         linarith
  have hb : β ^ 3 ≤ β := by
    have : β ^ 3 = β * β ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right hβ (pow_le_one₀ hβ hβ1)
  by_cases hcase : M ≤ 6 * β ^ 3
  · have h3 : 0 ≤ 24 / c * β := by positivity
    have : K * β = 6 * β + 24 / c * β := by rw [hK]; ring
    linarith
  push Not at hcase
  have hM0 : 0 < M := lt_of_le_of_lt (by positivity) hcase
  have hΔ1 : M / 2 ≤ Δ := by linarith
  have hΔ2 : Δ ≤ M := by
    refine le_of_sq_le_sq (le_trans ?_ h2) hM
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  have h3 : c * M ^ 2 * Δ ^ 2 ≤ 6 * β ^ 3 * M := by
    have h4 : (M - Δ) * (M + Δ) ≤ (3 * β ^ 3) * (2 * M) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    nlinarith
  have h5 : c * M ^ 2 * (M / 2) ^ 2 ≤ c * M ^ 2 * Δ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hΔ1 2) (by positivity)
  have h6 : M * (c * M ^ 3) ≤ M * (24 * β ^ 3) := by nlinarith
  have h7 : c * M ^ 3 ≤ 24 * β ^ 3 := le_of_mul_le_mul_left h6 hM0
  have h8 : M ^ 3 ≤ (K * β) ^ 3 := by
    have h9 : M ^ 3 ≤ 24 / c * β ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    have h10 : 24 / c ≤ K ^ 3 := by
      calc 24 / c ≤ K := by rw [hK]; linarith
        _ ≤ K ^ 3 := le_self_pow₀ hK1 (by norm_num)
    calc M ^ 3 ≤ 24 / c * β ^ 3 := h9
      _ ≤ K ^ 3 * β ^ 3 := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = (K * β) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h8

theorem abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
    rw [abs_of_nonpos hx, abs_of_nonpos (by linarith)]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- A change `θ` of the log odds changes the probability by a relative amount at most `θ e^θ`. -/
theorem prob_change {o o' θ : ℝ} (ho : 0 < o) (ho' : 0 < o')
    (h : |Real.log o' - Real.log o| ≤ θ) :
    |o' / (1 + o') - o / (1 + o)| ≤ θ * Real.exp θ * (o / (1 + o)) := by
  have e : o' / (1 + o') - o / (1 + o) =
      o / (1 + o) * ((Real.exp (Real.log o' - Real.log o) - 1) / (1 + o')) := by
    rw [Real.exp_sub, Real.exp_log ho, Real.exp_log ho']
    field_simp
    ring
  have h0 : 0 ≤ o / (1 + o) := by positivity
  rw [e, abs_mul, abs_of_nonneg h0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + o')]
  refine (div_le_self (abs_nonneg _) (by linarith)).trans ((abs_exp_sub_one_le' _).trans ?_)
  exact mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le ((abs_nonneg _).trans h)

/-- The change of `log (1 - p)` in terms of the messages. -/
theorem log_vac_change {d : ℕ} (hd : 2 ≤ d) {p q M : ℝ} (hp : 0 ≤ p ∧ p ≤ qMax d)
    (hq : 0 ≤ q ∧ q ≤ qMax d) (h : |msg d p - msg d q| ≤ M) :
    |Real.log (1 - p) - Real.log (1 - q)| ≤ 216 * M / d := by
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  have hm := qMax_le hd
  have h1 : d * |p - q| ≤ 12 * M := by
    have hx := Real.sq_sqrt (mul_nonneg hd0.le hp.1)
    have hy := Real.sq_sqrt (mul_nonneg hd0.le hq.1)
    have hx0 := Real.sqrt_nonneg (d * p)
    have hy0 := Real.sqrt_nonneg (d * q)
    have hx6 := mul_le_of_le_qMax hd hp.2
    have hy6 := mul_le_of_le_qMax hd hq.2
    have hxy := ((msg_abs_bounds d hp.1 (hp.2.trans hm) hq.1 (hq.2.trans hm)).1).trans h
    set x := √(d * p)
    set y := √(d * q)
    have hx' : x ≤ 6 := by nlinarith
    have hy' : y ≤ 6 := by nlinarith
    have e : d * |p - q| = |x - y| * (x + y) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ x + y), ← abs_mul]
      nth_rw 1 [← abs_of_nonneg hd0.le]
      rw [← abs_mul]
      congr 1
      linarith [hx, hy]
    rw [e]
    calc _ ≤ M * 12 := mul_le_mul hxy (by linarith) (by linarith) ((abs_nonneg _).trans hxy)
      _ = _ := by ring
  have h2 : |Real.log (1 - p) - Real.log (1 - q)| ≤ 18 * |p - q| := by
    have key : ∀ a b : ℝ, 1 / 18 ≤ a → 1 / 18 ≤ b → Real.log a - Real.log b ≤ 18 * |a - b| := by
      intro a b ha hb
      have hb0 : 0 < b := by linarith
      have ha0 : 0 < a := by linarith
      rw [← Real.log_div ha0.ne' hb0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
      rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
      have h3 := le_abs_self (a - b)
      have h4 := abs_nonneg (a - b)
      nlinarith
    have k1 := key (1 - p) (1 - q) (by linarith [hp.2]) (by linarith [hq.2])
    have k2 := key (1 - q) (1 - p) (by linarith [hq.2]) (by linarith [hp.2])
    rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg] at k1
    rw [show 1 - q - (1 - p) = p - q by ring] at k2
    rw [abs_le]
    constructor <;> linarith
  rw [le_div_iff₀ hd0]
  nlinarith

/-! ## The tilted weight -/

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → ℝ}
  {g : (V → Bool) → ℝ} {b : ℝ}

/-- The weight of the tilted law. -/
def tiltW (G : SimpleGraph V) (ℓ : V → ℝ) (g : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  hcW G ℓ σ * Real.exp (g σ)

theorem tiltW_eq_zero {σ : V → Bool} : tiltW G ℓ g σ = 0 ↔ hcW G ℓ σ = 0 := by
  simp [tiltW, (Real.exp_pos (g σ)).ne']

theorem tiltW_indepWeight (hℓ : ∀ v, 0 ≤ ℓ v) (g : (V → Bool) → ℝ) :
    IndepWeight G (tiltW G ℓ g) where
  nonneg σ := mul_nonneg ((hcW_indepWeight G hℓ).nonneg σ) (Real.exp_pos _).le
  pos := mul_pos (hcW_indepWeight G hℓ).pos (Real.exp_pos _)
  indep σ h := (hcW_indepWeight G hℓ).indep σ fun h0 => h (tiltW_eq_zero.2 h0)

theorem tilt_hc_eq (hℓ : ∀ v, 0 ≤ ℓ v) (g : (V → Bool) → ℝ) :
    tilt (hc G ℓ) g = gibbs (tiltW G ℓ g) := by
  have hZ : 0 < ∑ σ, hcW G ℓ σ :=
    Finset.sum_pos' (fun σ _ => (hcW_indepWeight G hℓ).nonneg σ)
      ⟨_, mem_univ _, (hcW_indepWeight G hℓ).pos⟩
  funext σ
  have e : ∀ τ, hc G ℓ τ * Real.exp (g τ) = tiltW G ℓ g τ / ∑ τ', hcW G ℓ τ' := fun τ => by
    rw [tiltW, hc, gibbs, div_mul_eq_mul_div]
  simp only [tilt, gibbs, e, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hZ.ne']

/-- The effective activity is within a factor `e^{±b}` of the activity. -/
theorem eff_tiltW (hℓ : ∀ v, 0 ≤ ℓ v)
    (hg : ∀ σ v, hcW G ℓ σ ≠ 0 → |g σ - g (Function.update σ v false)| ≤ b) (Q : St V) :
    cut ℓ Q.1 Q.2 * Real.exp (-b) ≤ eff G (tiltW G ℓ g) Q ∧
      eff G (tiltW G ℓ g) Q ≤ cut ℓ Q.1 Q.2 * Real.exp b := by
  by_cases hQ : Q.2 ∈ Q.1
  · simp [eff, cut, hQ]
  rw [cut, ite_eq_right hQ]
  refine eff_bounds (tiltW_indepWeight hℓ g) hQ (fun σ h0 hσ => ?_) fun σ h0 hσ => ?_
  · have hu := hcW_update G ℓ hσ
    have hw := (hcW_indepWeight G hℓ).nonneg σ
    have hv := hℓ Q.2
    simp only [tiltW, hu]
    by_cases hz : ℓ Q.2 = 0
    · simp [hz]
    have h1 := hg (Function.update σ Q.2 true) Q.2 (by
      rw [hu]; exact mul_ne_zero hz fun h => h0 (tiltW_eq_zero.2 h))
    rw [Function.update_idem, ← (vac_insert _ _ _ |>.1 hσ).1, Function.update_eq_self,
      abs_le] at h1
    have hc0 : 0 ≤ ℓ Q.2 * hcW G ℓ σ := mul_nonneg hv hw
    constructor
    · calc _ = ℓ Q.2 * hcW G ℓ σ * Real.exp (-b + g σ) := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h1.1])) hc0
    · calc _ ≤ ℓ Q.2 * hcW G ℓ σ * Real.exp (b + g σ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h1.2])) hc0
        _ = _ := by rw [Real.exp_add]; ring
  · rw [tiltW, hcW_update G ℓ hσ, tiltW_eq_zero.1 h0]; simp

theorem eff_tiltW_log (hℓ : ∀ v, 0 ≤ ℓ v)
    (hg : ∀ σ v, hcW G ℓ σ ≠ 0 → |g σ - g (Function.update σ v false)| ≤ b) (Q : St V) :
    (eff G (tiltW G ℓ g) Q = 0 ∧ cut ℓ Q.1 Q.2 = 0) ∨
      (0 < eff G (tiltW G ℓ g) Q ∧ 0 < cut ℓ Q.1 Q.2 ∧
        |Real.log (eff G (tiltW G ℓ g) Q) - Real.log (cut ℓ Q.1 Q.2)| ≤ b) := by
  obtain ⟨h1, h2⟩ := eff_tiltW hℓ hg Q
  rcases (cut_nonneg hℓ Q.1 Q.2).eq_or_lt with h0 | h0
  · left
    rw [← h0, zero_mul] at h1 h2
    exact ⟨le_antisymm h2 h1, h0.symm⟩
  · right
    have h3 := (mul_pos h0 (Real.exp_pos (-b))).trans_le h1
    refine ⟨h3, h0, ?_⟩
    have l1 := Real.log_le_log (mul_pos h0 (Real.exp_pos (-b))) h1
    have l2 := Real.log_le_log h3 h2
    rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at l1 l2
    rw [abs_le]
    constructor <;> linarith

theorem po_deleted (w : (V → Bool) → ℝ) {Q : St V} (hQ : Q.2 ∈ Q.1) : po w Q = 0 := by
  have h0 : oz w Q.1 Q.2 = 0 := Finset.sum_eq_zero fun σ _ => by
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    rw [h1 _ hQ] at h2
    exact absurd h2 (by decide)
  rw [po, h0, zero_div]

/-- Below the top at most `d` slots remain. -/
theorem card_slots_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {Q : St V} (hQ : Nontop G Q) :
    (G.neighborFinset Q.2 \ Q.1).card ≤ d := by
  obtain ⟨u, hu, hadj⟩ := hQ
  have hsub : G.neighborFinset Q.2 \ Q.1 ⊆ (G.neighborFinset Q.2).erase u := fun x hx => by
    rw [mem_sdiff] at hx
    exact mem_erase.2 ⟨fun h => hx.2 (h ▸ hu), hx.1⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree] at h1
  have := hdeg Q.2
  omega

theorem child_nontop (ρ : Ord V) (Q : St V) {u : V} (hu : u ∈ G.neighborFinset Q.2) :
    Nontop G (child G ρ Q u) :=
  ⟨Q.2, by simp [child], ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).symm⟩

theorem subset_child (ρ : Ord V) (Q : St V) (u : V) : Q.1 ⊆ (child G ρ Q u).1 :=
  Finset.subset_union_left

/-- All nontop messages change by at most `C b^{1/3}`. Here `β³ = b`. -/
theorem nontop_change {c : ℝ} (hc : 0 < c) (H : SupBound c) {d : ℕ} (hS : Sys G d ℓ 1) {β : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hg : ∀ σ v, hcW G ℓ σ ≠ 0 → |g σ - g (Function.update σ v false)| ≤ β ^ 3) (Q : St V)
    (hQ : Nontop G Q) :
    |msg d (po (tiltW G ℓ g) Q) - msg d (pr G ℓ Q)| ≤ (6 + 24 / c) * β := by
  have hd := hS.two_le
  have hℓ := hS.nonneg
  have hb1 : β ^ 3 ≤ 1 := pow_le_one₀ hβ hβ1
  have hb0 : 0 ≤ β ^ 3 := by positivity
  have hw := tiltW_indepWeight (G := G) hℓ g
  have hle : ∀ v, ℓ v ≤ lamC d := fun v => by simpa using hS.le v
  have hcut : ∀ Q : St V, cut ℓ Q.1 Q.2 ≤ lamC d := fun Q => (cut_le hℓ _ _).trans (hle _)
  have heff : ∀ Q, 0 ≤ eff G (tiltW G ℓ g) Q ∧ eff G (tiltW G ℓ g) Q ≤ Real.exp 1 * lamC d :=
    fun Q => by
      obtain ⟨h1, h2⟩ := eff_tiltW hℓ hg Q
      have h0 := cut_nonneg hℓ Q.1 Q.2
      refine ⟨(mul_nonneg h0 (Real.exp_pos _).le).trans h1, h2.trans ?_⟩
      rw [mul_comm]
      exact mul_le_mul (Real.exp_le_exp.2 hb1) (hcut Q) h0 (Real.exp_pos _).le
  set ρ := Fintype.equivFin V
  have hpt : ∀ Q, 0 ≤ po (tiltW G ℓ g) Q ∧ po (tiltW G ℓ g) Q ≤ qMax d := fun Q => by
    refine ⟨po_nonneg hw Q, ?_⟩
    rw [po_recursion hw ρ Q]
    exact par_le_qMax (heff Q).1 (heff Q).2 fun u _ => ⟨po_nonneg hw _, (po_lt_one hw _).le⟩
  have hpr : ∀ Q, 0 ≤ pr G ℓ Q ∧ pr G ℓ Q ≤ qMax d := fun Q =>
    ⟨pr_nonneg G hℓ Q, pr_le_qMax hℓ (fun v => (hle v).trans (lamC_le_exp hd)) Q⟩
  set f : St V → ℝ := fun Q =>
    if Nontop G Q then |msg d (po (tiltW G ℓ g) Q) - msg d (pr G ℓ Q)| else 0 with hf
  have : Nonempty (St V) := ⟨Q⟩
  obtain ⟨Q₀, hQ₀⟩ := Finite.exists_max f
  have hf0 : 0 ≤ f Q₀ := by
    simp only [hf]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hall : ∀ Q', Nontop G Q' →
      |msg d (po (tiltW G ℓ g) Q') - msg d (pr G ℓ Q')| ≤ f Q₀ := fun Q' hQ' => by
    have := hQ₀ Q'
    simp only [hf] at this
    rwa [ite_eq_left hQ'] at this
  refine (hall Q hQ).trans ?_
  by_cases hN : Nontop G Q₀
  swap
  · have : f Q₀ = 0 := by simp only [hf]; rw [ite_eq_right hN]
    rw [this]; positivity
  set s := G.neighborFinset Q₀.2 \ Q₀.1 with hs
  set q₁ : V → ℝ := fun u => po (tiltW G ℓ g) (child G ρ Q₀ u)
  set q₂ : V → ℝ := fun u => pr G ℓ (child G ρ Q₀ u)
  have hdel : ∀ u ∈ G.neighborFinset Q₀.2, u ∉ s → u ∈ (child G ρ Q₀ u).1 := fun u hu hus => by
    rw [hs, mem_sdiff, not_and, not_not] at hus
    exact subset_child ρ Q₀ u (hus hu)
  have r1 : po (tiltW G ℓ g) Q₀ = par (eff G (tiltW G ℓ g) Q₀) s q₁ := by
    rw [po_recursion hw ρ Q₀]
    exact par_subset sdiff_subset fun u hu hus => po_deleted _ (hdel u hu hus)
  have r2 : pr G ℓ Q₀ = par (cut ℓ Q₀.1 Q₀.2) s q₂ := by
    rw [weitzRecursion V G ℓ hℓ ρ Q₀]
    refine par_subset sdiff_subset fun u hu hus => ?_
    rw [pr_eq_po]
    exact po_deleted _ (hdel u hu hus)
  have hcard : s.card ≤ d := card_slots_le hS.degree_le hN
  have hc0 := cut_nonneg hℓ Q₀.1 Q₀.2
  have h2 := H d hd V s hcard (cut ℓ Q₀.1 Q₀.2) q₁ q₂ hc0 (hcut Q₀) (fun u _ => hpt _)
    (fun u _ => hpr _) (f Q₀)
    (fun u hu => hall _ (child_nontop ρ Q₀ (mem_sdiff.1 hu).1)) hf0
  have h1 := activity_cost hd hb0 (heff Q₀).2 ((hcut Q₀).trans (lamC_le_exp hd))
    (fun u (_ : u ∈ s) => hpt (child G ρ Q₀ u)) (eff_tiltW_log hℓ hg Q₀)
  refine cubic_bound hc hf0 hβ hβ1 (Δ := |msg d (par (cut ℓ Q₀.1 Q₀.2) s q₁) -
    msg d (par (cut ℓ Q₀.1 Q₀.2) s q₂)|) ?_ (by rw [sq_abs]; exact h2)
  have e : f Q₀ = |msg d (po (tiltW G ℓ g) Q₀) - msg d (pr G ℓ Q₀)| := by
    simp only [hf]; rw [ite_eq_left hN]
  rw [e, r1, r2]
  exact (abs_sub_le _ (msg d (par (cut ℓ Q₀.1 Q₀.2) s q₁)) _).trans (by linarith)

/-- The change of the log odds at the top and the resulting relative changes. -/
theorem _root_.CriticalMixing.HardCoreUpper.nonlinearTilt : NonlinearTilt := by
  obtain ⟨c, hc, H⟩ := exists_supBound
  set K := 6 + 24 / c with hK
  have hK0 : 0 < K := by positivity
  set K₂ := 1 + 324 * K with hK₂
  set K₃ := K₂ * Real.exp K₂ with hK₃
  have hK₂0 : 0 < K₂ := by positivity
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨18 * K₃, by positivity, ?_⟩
  intro V _ _ G d ℓ hS g b hb0 hb1 hg v
  set β := b ^ (1 / 3 : ℝ) with hβ
  have hβ0 : 0 ≤ β := Real.rpow_nonneg hb0 _
  have hβ1 : β ≤ 1 := Real.rpow_le_one hb0 hb1 (by norm_num)
  have hβ3 : β ^ 3 = b := by
    rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  rw [← hβ3] at hg
  have hd := hS.two_le
  have hd2 := two_le_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hℓ := hS.nonneg
  have hw := tiltW_indepWeight (G := G) hℓ g
  have hle : ∀ v, ℓ v ≤ lamC d := fun v => by simpa using hS.le v
  have hnon := nontop_change hc H hS hβ0 hβ1 hg
  rw [← hK] at hnon
  have hb3 : β ^ 3 ≤ β := by
    have : β ^ 3 = β * β ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right hβ0 (pow_le_one₀ hβ0 hβ1)
  set ρ := Fintype.equivFin V
  have hpr : ∀ Q, 0 ≤ pr G ℓ Q ∧ pr G ℓ Q ≤ qMax d := fun Q =>
    ⟨pr_nonneg G hℓ Q, pr_le_qMax hℓ (fun v => (hle v).trans (lamC_le_exp hd)) Q⟩
  have hpt : ∀ Q, 0 ≤ po (tiltW G ℓ g) Q ∧ po (tiltW G ℓ g) Q ≤ qMax d := fun Q => by
    refine ⟨po_nonneg hw Q, ?_⟩
    rw [po_recursion hw ρ Q]
    obtain ⟨h1, h2⟩ := eff_tiltW hℓ hg Q
    have h0 := cut_nonneg hℓ Q.1 Q.2
    refine par_le_qMax ((mul_nonneg h0 (Real.exp_pos _).le).trans h1) (h2.trans ?_)
      fun u _ => ⟨po_nonneg hw _, (po_lt_one hw _).le⟩
    rw [mul_comm]
    exact mul_le_mul (Real.exp_le_exp.2 (pow_le_one₀ hβ0 hβ1)) ((cut_le hℓ _ _).trans (hle _)) h0
      (Real.exp_pos _).le
  rw [tilt_hc_eq hℓ, occ_gibbs]
  have hvar : var1 (gibbs (tiltW G ℓ g)) v =
      po (tiltW G ℓ g) (∅, v) * (1 - po (tiltW G ℓ g) (∅, v)) := by rw [var1, occ_gibbs]
  rw [hvar, var1, ← pr_empty]
  have hp := hpr (∅, v)
  have hp' := hpt (∅, v)
  have main : |po (tiltW G ℓ g) (∅, v) - pr G ℓ (∅, v)| ≤ K₃ * β * pr G ℓ (∅, v) := by
    have r1 := po_recursion hw ρ (∅, v)
    have r2 := weitzRecursion V G ℓ hℓ ρ (∅, v)
    rcases eff_tiltW_log hℓ hg (∅, v) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h1, par_zero] at r1
      rw [h2, par_zero] at r2
      rw [r1, r2]; simp
    set q₁ : V → ℝ := fun u => po (tiltW G ℓ g) (child G ρ (∅, v) u)
    set q₂ : V → ℝ := fun u => pr G ℓ (child G ρ (∅, v) u)
    have hP1 : 0 < ∏ u ∈ G.neighborFinset v, (1 - q₁ u) := vac_pos fun u _ => po_lt_one hw _
    have hP2 : 0 < ∏ u ∈ G.neighborFinset v, (1 - q₂ u) := vac_pos fun u _ => pr_lt_one G hℓ _
    have hsum : |∑ u ∈ G.neighborFinset v, (Real.log (1 - q₁ u) - Real.log (1 - q₂ u))| ≤
        324 * (K * β) := by
      calc _ ≤ ∑ u ∈ G.neighborFinset v, |Real.log (1 - q₁ u) - Real.log (1 - q₂ u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ G.neighborFinset v, 216 * (K * β) / d := Finset.sum_le_sum fun u hu =>
            log_vac_change hd (hpt _) (hpr _) (hnon _ (child_nontop ρ (∅, v) hu))
        _ = G.degree v * (216 * (K * β) / d) := by
            rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ (d + 1) * (216 * (K * β) / d) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS.degree_le v) (by positivity)
        _ ≤ 324 * (K * β) := by
            rw [← mul_div_assoc, div_le_iff₀ hd0]
            nlinarith [mul_nonneg hK0.le hβ0]
    have hθ : |Real.log (eff G (tiltW G ℓ g) (∅, v) * ∏ u ∈ G.neighborFinset v, (1 - q₁ u)) -
        Real.log (cut ℓ ∅ v * ∏ u ∈ G.neighborFinset v, (1 - q₂ u))| ≤ K₂ * β := by
      rw [Real.log_mul h1.ne' hP1.ne', Real.log_mul h2.ne' hP2.ne',
        Real.log_prod fun u _ => (sub_pos.2 (po_lt_one hw _)).ne',
        Real.log_prod fun u _ => (sub_pos.2 (pr_lt_one G hℓ _)).ne', add_sub_add_comm,
        ← Finset.sum_sub_distrib]
      refine (abs_add_le _ _).trans ((add_le_add h3 hsum).trans ?_)
      rw [hK₂]
      linarith
    have key := prob_change (mul_pos h2 hP2) (mul_pos h1 hP1) hθ
    change |par _ _ _ - par _ _ _| ≤ _ * par _ _ _ at key
    rw [← r1, ← r2] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hp.1)
    rw [hK₃]
    calc K₂ * β * Real.exp (K₂ * β) ≤ K₂ * β * Real.exp K₂ :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_of_le_one_right hK₂0.le hβ1))
            (by positivity)
      _ = _ := by ring
  set p := pr G ℓ (∅, v)
  set p' := po (tiltW G ℓ g) (∅, v)
  have hm := one_sub_qMax hd
  have hβp : 0 ≤ K₃ * β * p := mul_nonneg (mul_nonneg hK₃0.le hβ0) hp.1
  constructor
  · linarith
  · have e : p' * (1 - p') - p * (1 - p) = (p' - p) * (1 - p' - p) := by ring
    have h1 : |1 - p' - p| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hp'.1, hp'.2, qMax_lt_one hd]
    rw [e, abs_mul]
    calc _ ≤ |p' - p| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ K₃ * β * p := by rw [mul_one]; exact main
      _ ≤ K₃ * β * p * (18 * (1 - p)) := le_mul_of_one_le_right hβp (by linarith [hp.2])
      _ = _ := by ring

end CriticalMixing.HardCoreUpper.Recursion
