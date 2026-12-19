import CriticalMixing.HardCore.Upper.Influence.Walk

/-!
# The influence bound (4.11)

The proof is algebraic and uses no derivative. Put `m' = m` with `u` deleted.

* `occ_cut`: `(1 - p_u) (𝔼_{m'} X_w - 𝔼_m X_w) = - Cov_m (X_u, X_w)`.
* `cov_eq_var1_mul`: `Cov (X_v, X_w) = p_v (1 - p_v) (1_{w = v} + 𝔼 X_w on G - v - N(v) - 𝔼 X_w on G - v)`.
* `telescope`: delete the neighbours of `v` one by one in the chosen order.

Together they give `∑_w |Cov_Q (X_v, X_w)| ≤ var_Q (1 + ∑_u p_u Φ(Q_u))` for every order, and induction on
the number of remaining vertices gives the bound. `WeitzRecursion` is not needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ m : V → ℝ}

/-! ## Deleting one vertex -/

theorem hcW_cut_singleton (G : SimpleGraph V) (m : V → ℝ) (u : V) (σ : V → Bool) :
    hcW G (cut m {u}) σ = if σ u = true then 0 else hcW G m σ := by
  unfold hcW
  by_cases hI : Indep G σ
  · rw [ite_eq_left hI, ite_eq_left hI]
    by_cases hu : σ u = true
    · rw [ite_eq_left hu]
      exact Finset.prod_eq_zero (Finset.mem_univ u) (by rw [ite_eq_left hu, cut, ite_eq_left (by simp)])
    · rw [ite_eq_right hu]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : σ v = true
      · have : v ≠ u := fun h => hu (h ▸ hv)
        rw [ite_eq_left hv, ite_eq_left hv, cut, ite_eq_right (by simpa using this)]
      · rw [ite_eq_right hv, ite_eq_right hv]
  · rw [ite_eq_right hI, ite_eq_right hI]; split_ifs <;> rfl

/-- The weight of the configurations in which `w` is occupied. -/
def wOcc (G : SimpleGraph V) (m : V → ℝ) (w : V) : ℝ := ∑ σ, if σ w = true then hcW G m σ else 0

/-- The weight of the configurations in which `u` and `w` are occupied. -/
def wTwo (G : SimpleGraph V) (m : V → ℝ) (u w : V) : ℝ :=
  ∑ σ, if σ u = true ∧ σ w = true then hcW G m σ else 0

theorem occ_hc (G : SimpleGraph V) (m : V → ℝ) (w : V) :
    occ (hc G m) w = wOcc G m w / ∑ σ, hcW G m σ := by
  rw [occ_eq_sum, wOcc, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [hc, gibbs]

theorem cov_hc (G : SimpleGraph V) (m : V → ℝ) (u w : V) :
    cov (hc G m) u w = wTwo G m u w / ∑ σ, hcW G m σ - occ (hc G m) u * occ (hc G m) w := by
  rw [cov_eq_sum, wTwo, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [hc, gibbs]

theorem sum_hcW_cut (G : SimpleGraph V) (m : V → ℝ) (u : V) :
    ∑ σ, hcW G (cut m {u}) σ = ∑ σ, hcW G m σ - wOcc G m u := by
  rw [wOcc, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by rw [hcW_cut_singleton]; split_ifs <;> simp

theorem wOcc_cut (G : SimpleGraph V) (m : V → ℝ) (u w : V) :
    wOcc G (cut m {u}) w = wOcc G m w - wTwo G m u w := by
  rw [wOcc, wOcc, wTwo, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hcW_cut_singleton]
  by_cases h1 : σ u = true <;> by_cases h2 : σ w = true <;> simp [h1, h2]

theorem occ_lt_one (G : SimpleGraph V) (hm : ∀ v, 0 ≤ m v) (u : V) : occ (hc G m) u < 1 := by
  have h1 := sum_hcW_pos G (cut_nonneg hm {u})
  have h2 := sum_hcW_pos G hm
  rw [sum_hcW_cut] at h1
  rw [occ_hc, div_lt_one h2]
  linarith

/-- Deleting `u` changes the mean at `w` by `- Cov (X_u, X_w) / (1 - p_u)`. -/
theorem occ_cut (G : SimpleGraph V) (hm : ∀ v, 0 ≤ m v) (u w : V) :
    (1 - occ (hc G m) u) * (occ (hc G (cut m {u})) w - occ (hc G m) w) = -cov (hc G m) u w := by
  have h1 := sum_hcW_pos G (cut_nonneg hm {u})
  have h2 := sum_hcW_pos G hm
  rw [cov_hc, occ_hc, occ_hc, occ_hc, wOcc_cut]
  rw [sum_hcW_cut] at h1 ⊢
  have h1' := h1.ne'
  have h2' := h2.ne'
  field_simp
  ring

/-! ## Occupying one vertex -/

/-- An occupied vertex vacates its neighbours. -/
theorem hcW_update_true (G : SimpleGraph V) (m : V → ℝ) (v : V) {τ : V → Bool} (hτ : τ v = false) :
    hcW G m (Function.update τ v true) = m v * hcW G (cut m (insert v (G.neighborFinset v))) τ := by
  by_cases hN : ∀ u, G.Adj v u → τ u = false
  · have hI : Indep G (Function.update τ v true) ↔ Indep G τ := by
      constructor
      · intro h x y hxy ⟨hx, hy⟩
        have h1 : x ≠ v := fun e => by rw [e, hτ] at hx; cases hx
        have h2 : y ≠ v := fun e => by rw [e, hτ] at hy; cases hy
        exact h x y hxy ⟨by rw [Function.update_of_ne h1]; exact hx,
          by rw [Function.update_of_ne h2]; exact hy⟩
      · intro h x y hxy ⟨hx, hy⟩
        by_cases h1 : x = v
        · subst h1
          rw [Function.update_of_ne hxy.ne'] at hy
          rw [hN y hxy] at hy; cases hy
        · by_cases h2 : y = v
          · subst h2
            rw [Function.update_of_ne hxy.ne] at hx
            rw [hN x hxy.symm] at hx; cases hx
          · rw [Function.update_of_ne h1] at hx
            rw [Function.update_of_ne h2] at hy
            exact h x y hxy ⟨hx, hy⟩
    unfold hcW
    rw [hI]
    split_ifs with h
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
        ← Finset.mul_prod_erase Finset.univ (fun x => if τ x = true then
          cut m (insert v (G.neighborFinset v)) x else 1) (Finset.mem_univ v)]
      simp only [Function.update_self, ite_true, hτ, Bool.false_eq_true, ite_false, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxv := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hxv]
      by_cases hx1 : τ x = true
      · rw [ite_eq_left hx1, ite_eq_left hx1, cut, ite_eq_right]
        rw [Finset.mem_insert, G.mem_neighborFinset]
        rintro (h' | h')
        · exact hxv h'
        · rw [hN x h'] at hx1; cases hx1
      · rw [ite_eq_right hx1, ite_eq_right hx1]
    · rw [mul_zero]
  · push Not at hN
    obtain ⟨u, hu, hτu⟩ := hN
    have hτu' : τ u = true := by simpa using hτu
    have h1 : hcW G m (Function.update τ v true) = 0 := by
      unfold hcW
      rw [ite_eq_right]
      intro h
      exact h v u hu ⟨Function.update_self _ _ _, by rw [Function.update_of_ne hu.ne']; exact hτu'⟩
    have h2 : hcW G (cut m (insert v (G.neighborFinset v))) τ = 0 := by
      unfold hcW
      split_ifs
      · refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
        rw [ite_eq_left hτu', cut, ite_eq_left (by simp [hu])]
      · rfl
    rw [h1, h2, mul_zero]

/-- Sums over the configurations in which `v` is occupied. -/
theorem sum_occupied (G : SimpleGraph V) (m : V → ℝ) (v : V) (g : (V → Bool) → ℝ)
    (hg : ∀ τ, g (Function.update τ v true) = g τ) :
    ∑ σ, (if σ v = true then hcW G m σ * g σ else 0) =
      m v * ∑ τ, hcW G (cut m (insert v (G.neighborFinset v))) τ * g τ := by
  have h1 : ∑ σ, (if σ v = true then hcW G m σ * g σ else 0) =
      ∑ τ with τ v = false, hcW G m (Function.update τ v true) * g τ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun σ => Function.update σ v false) (fun τ => Function.update τ v true)
      ?_ ?_ ?_ ?_ ?_
    · intro σ _; simp
    · intro τ _; simp
    · intro σ hσ
      have : σ v = true := by simpa using hσ
      rw [Function.update_idem, ← this, Function.update_eq_self]
    · intro τ hτ
      have : τ v = false := by simpa using hτ
      rw [Function.update_idem, ← this, Function.update_eq_self]
    · intro σ hσ
      have : σ v = true := by simpa using hσ
      have e : Function.update σ v true = σ := by rw [← this, Function.update_eq_self]
      rw [Function.update_idem, e, ← hg (Function.update σ v false), Function.update_idem, e]
  rw [h1, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rw [hcW_update_true G m v hτ, mul_assoc]
  · have : hcW G (cut m (insert v (G.neighborFinset v))) τ = 0 := by
      have hτ' : τ v = true := by simpa using hτ
      unfold hcW
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [ite_eq_left hτ', cut, ite_eq_left (by simp)])
      · rfl
    rw [this, zero_mul, mul_zero]

/-- The covariance as a difference of means on two smaller graphs. -/
theorem cov_eq_var1_mul (G : SimpleGraph V) (hm : ∀ v, 0 ≤ m v) (v w : V) :
    cov (hc G m) v w = var1 (hc G m) v * ((if w = v then 1 else 0) +
      (occ (hc G (cut m (insert v (G.neighborFinset v)))) w - occ (hc G (cut m {v})) w)) := by
  by_cases hw : w = v
  · subst hw
    rw [ite_eq_left rfl, cov_self, occ_hc_zero, occ_hc_zero]
    · ring
    · simp [cut]
    · simp [cut]
  · set m' := cut m (insert v (G.neighborFinset v)) with hm'
    have hZ := sum_hcW_pos G hm
    have hZ' : 0 < ∑ σ, hcW G m' σ := sum_hcW_pos G (cut_nonneg hm _)
    have e1 : wOcc G m v = m v * ∑ σ, hcW G m' σ := by
      have := sum_occupied G m v (fun _ => 1) fun _ => rfl
      simpa [wOcc] using this
    have e2 : wTwo G m v w = m v * wOcc G m' w := by
      have := sum_occupied G m v (fun σ => if σ w = true then 1 else 0) fun τ => by
        rw [Function.update_of_ne hw]
      rw [wTwo, wOcc]
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
        (this.trans (congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)))
      · by_cases h1 : σ v = true <;> by_cases h2 : σ w = true <;> simp [h1, h2]
      · rw [hm']; split_ifs <;> simp
    have e3 : wTwo G m v w / ∑ σ, hcW G m σ = occ (hc G m) v * occ (hc G m') w := by
      rw [occ_hc, occ_hc, e1, e2]
      field_simp
    have h1 := occ_lt_one G hm v
    have h2 := occ_cut G hm v w
    have h3 := cov_hc G m v w
    rw [e3] at h3
    have h4 : (1 : ℝ) - occ (hc G m) v ≠ 0 := by linarith
    rw [ite_eq_right hw, zero_add, var1]
    linear_combination (1 - occ (hc G m) v) * h3 + occ (hc G m) v * h2

/-! ## Deleting the neighbours in order -/

theorem telescope (ρ : Ord V) (F : Finset V → ℝ) (s : Finset V) :
    ∑ u ∈ s, (F (insert u (s.filter fun w => ρ w < ρ u)) - F (s.filter fun w => ρ w < ρ u)) =
      F s - F ∅ := by
  induction s using Finset.induction_on_max_value ρ with
  | empty => simp
  | insert a s ha hmax ih =>
    have h1 : (insert a s).filter (fun w => ρ w < ρ a) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)]
      refine Finset.filter_true_of_mem fun x hx => lt_of_le_of_ne (hmax x hx) fun h => ha ?_
      rwa [← ρ.injective h]
    have h2 : ∀ u ∈ s, (insert a s).filter (fun w => ρ w < ρ u) = s.filter fun w => ρ w < ρ u := by
      intro u hu
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hmax u hu))]
    rw [Finset.sum_insert ha, h1, Finset.sum_congr rfl fun u hu => by rw [h2 u hu], ih]
    ring

theorem cut_cut (ℓ : V → ℝ) (A B : Finset V) : cut (cut ℓ A) B = cut ℓ (A ∪ B) := by
  funext v
  unfold cut
  by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp [h1, h2]

/-- One step: the row of absolute covariances at a query, for one order. -/
theorem sum_abs_cov_le (hℓ : ∀ v, 0 ≤ ℓ v) (ρ : Ord V) (Q : St V) :
    ∑ w, |cov (hc G (cut ℓ Q.1)) Q.2 w| ≤ var1 (hc G (cut ℓ Q.1)) Q.2 *
      (1 + ∑ u ∈ G.neighborFinset Q.2, (1 - pr G ℓ (child G ρ Q u))⁻¹ *
        ∑ w, |cov (hc G (cut ℓ (child G ρ Q u).1)) u w|) := by
  obtain ⟨A, v⟩ := Q
  set m := cut ℓ A with hmdef
  have hm : ∀ x, 0 ≤ m x := cut_nonneg hℓ A
  have hvar : 0 ≤ var1 (hc G m) v := mul_nonneg (occ_nonneg' (hc_isLaw G hm) v)
    (by linarith [occ_lt_one G hm v])
  have key : ∀ w, occ (hc G (cut m (insert v (G.neighborFinset v)))) w - occ (hc G (cut m {v})) w =
      ∑ u ∈ G.neighborFinset v, -((1 - pr G ℓ (child G ρ (A, v) u))⁻¹ *
        cov (hc G (cut ℓ (child G ρ (A, v) u).1)) u w) := by
    intro w
    have h := telescope ρ (fun B => occ (hc G (cut m (insert v B))) w) (G.neighborFinset v)
    rw [← insert_empty_eq v, ← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    set B := (G.neighborFinset v).filter fun w => ρ w < ρ u
    have hc1 : (child G ρ (A, v) u).1 = A ∪ insert v B := rfl
    have e1 : cut m (insert v B) = cut ℓ (child G ρ (A, v) u).1 := by rw [hmdef, cut_cut, hc1]
    have e2 : cut m (insert v (insert u B)) = cut (cut ℓ (child G ρ (A, v) u).1) {u} := by
      rw [hmdef, cut_cut, cut_cut, hc1]
      congr 1
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hm' := cut_nonneg hℓ (child G ρ (A, v) u).1
    have h1 := occ_cut G hm' u w
    have h2 : (1 : ℝ) - pr G ℓ (child G ρ (A, v) u) ≠ 0 := by
      have := occ_lt_one G hm' u
      have e : pr G ℓ (child G ρ (A, v) u) = occ (hc G (cut ℓ (child G ρ (A, v) u).1)) u := rfl
      rw [e]; linarith
    show occ (hc G (cut m (insert v (insert u B)))) w - occ (hc G (cut m (insert v B))) w = _
    rw [e1, e2, ← mul_neg, ← h1, ← mul_assoc]
    rw [show (1 : ℝ) - occ (hc G (cut ℓ (child G ρ (A, v) u).1)) u =
      1 - pr G ℓ (child G ρ (A, v) u) from rfl, inv_mul_cancel₀ h2, one_mul]
  have hinv : ∀ u, 0 ≤ (1 - pr G ℓ (child G ρ (A, v) u))⁻¹ := fun u =>
    inv_nonneg.2 (by linarith [pr_le_one (G := G) hℓ (child G ρ (A, v) u)])
  calc ∑ w, |cov (hc G m) v w|
      ≤ ∑ w, var1 (hc G m) v * ((if w = v then 1 else 0) + ∑ u ∈ G.neighborFinset v,
          (1 - pr G ℓ (child G ρ (A, v) u))⁻¹ * |cov (hc G (cut ℓ (child G ρ (A, v) u).1)) u w|) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [cov_eq_var1_mul G hm, abs_mul, abs_of_nonneg hvar, key w]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hvar
        · split_ifs <;> simp
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun u _ => by rw [abs_neg, abs_mul, abs_of_nonneg (hinv u)]
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]

theorem cov_dead {Q : St V} (h : ¬Live ℓ Q) (w : V) : cov (hc G (cut ℓ Q.1)) Q.2 w = 0 := by
  have h1 : occ (hc G (cut ℓ Q.1)) Q.2 = 0 := pr_dead h
  by_cases hz : cut ℓ Q.1 Q.2 = 0
  · rw [cov_hc, h1, zero_mul, sub_zero, wTwo, Finset.sum_eq_zero, zero_div]
    intro σ _
    split_ifs with hs
    · unfold hcW
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ Q.2) (by rw [ite_eq_left hs.1, hz])
      · rfl
    · rfl
  · exfalso
    unfold cut at hz
    split_ifs at hz with h2
    · exact hz rfl
    · exact h ⟨h2, hz⟩

theorem sum_abs_cov_le_Phi (hℓ : ∀ v, 0 ≤ ℓ v) {Ω : V → Ord V → ℝ} (hΩ : IsOrd Ω) :
    ∀ (k : ℕ) (Q : St V), (Finset.univ \ Q.1).card ≤ k → Live ℓ Q →
      ∑ w, |cov (hc G (cut ℓ Q.1)) Q.2 w| ≤ var1 (hc G (cut ℓ Q.1)) Q.2 * Phi G Ω ℓ k Q
  | 0, Q, hk, hl => by
    exfalso
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    exact hl.1 (Finset.sdiff_eq_empty_iff_subset.1 this (Finset.mem_univ _))
  | k + 1, Q, hk, hl => by
    have hm := cut_nonneg hℓ Q.1
    have hvar : 0 ≤ var1 (hc G (cut ℓ Q.1)) Q.2 := mul_nonneg (occ_nonneg' (hc_isLaw G hm) _)
      (by linarith [occ_lt_one G hm Q.2])
    have h1 : ∀ ρ, ∑ w, |cov (hc G (cut ℓ Q.1)) Q.2 w| ≤ var1 (hc G (cut ℓ Q.1)) Q.2 *
        (1 + ∑ u ∈ G.neighborFinset Q.2, pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u)) := by
      intro ρ
      refine (sum_abs_cov_le hℓ ρ Q).trans (mul_le_mul_of_nonneg_left ?_ hvar)
      refine add_le_add le_rfl (Finset.sum_le_sum fun u _ => ?_)
      by_cases hlu : Live ℓ (child G ρ Q u)
      · have hcard : (Finset.univ \ (child G ρ Q u).1).card ≤ k := by
          have h2 : Finset.univ \ (child G ρ Q u).1 ⊂ Finset.univ \ Q.1 := by
            have h3 : Finset.univ \ (child G ρ Q u).1 ⊆ Finset.univ \ Q.1 :=
              Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left
            rw [Finset.ssubset_iff_of_subset h3]
            exact ⟨Q.2, by simpa using hl.1, by simp [child]⟩
          have := Finset.card_lt_card h2
          omega
        have h3 := sum_abs_cov_le_Phi hℓ hΩ k (child G ρ Q u) hcard hlu
        have h4 : 0 < 1 - pr G ℓ (child G ρ Q u) := by
          have := occ_lt_one G (cut_nonneg hℓ (child G ρ Q u).1) (child G ρ Q u).2
          have e : pr G ℓ (child G ρ Q u) =
            occ (hc G (cut ℓ (child G ρ Q u).1)) (child G ρ Q u).2 := rfl
          rw [e]; linarith
        rw [inv_mul_le_iff₀ h4]
        refine h3.trans (le_of_eq ?_)
        show pr G ℓ (child G ρ Q u) * (1 - pr G ℓ (child G ρ Q u)) * _ = _
        ring
      · have h3 : ∀ w, cov (hc G (cut ℓ (child G ρ Q u).1)) u w = 0 := cov_dead hlu
        simp [h3, pr_dead hlu]
    rw [Phi, ite_eq_left hl]
    calc ∑ w, |cov (hc G (cut ℓ Q.1)) Q.2 w|
        ≤ ∑ ρ, Ω Q.2 ρ * (var1 (hc G (cut ℓ Q.1)) Q.2 * (1 + ∑ u ∈ G.neighborFinset Q.2,
            pr G ℓ (child G ρ Q u) * Phi G Ω ℓ k (child G ρ Q u))) := by
          rw [← ord_sum_const hΩ Q.2 (∑ w, |cov (hc G (cut ℓ Q.1)) Q.2 w|)]
          exact ord_sum_mono hΩ _ h1
      _ = _ := by
          simp only [mul_left_comm (Ω Q.2 _), ← Finset.mul_sum]
          simp only [mul_add, Finset.sum_add_distrib, mul_one, (hΩ Q.2).sum_eq_one]

/-- The influence bound (4.11). -/
theorem influenceBound_unconditional : InfluenceBound := by
  intro V _ _ G ℓ Ω hℓ hΩ v hv
  have h := sum_abs_cov_le_Phi (G := G) hℓ hΩ (Fintype.card V) (∅, v) (Finset.card_le_univ _)
    ⟨Finset.notMem_empty _, hv⟩
  have e : cut ℓ ∅ = ℓ := by funext x; simp [cut]
  simpa only [e] using h

/-- The influence bound (4.11), in the form planned in `Interfaces.lean`. The hypothesis is not used. -/
theorem influenceBound (_h : WeitzRecursion) : InfluenceBound := influenceBound_unconditional

end CriticalMixing.HardCoreUpper
