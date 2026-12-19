import CriticalMixing.HardCore.Upper.High.Walk
import CriticalMixing.HardCore.Upper.Influence.Scales
import CriticalMixing.HardCore.Upper.Influence.Walk

/-!
# The interior marginal bound (9.3)

If the derivative mass of a live nontop query survives `K` steps up to `δ ^ 6`, then the marginal of its label
in the full free graph is at least `(1 - δ) / d`.

Orders are chosen for each word (`T : List V → Ord V`), because the best order depends on the whole query.
`run G T Q w` is the query at the word `w`, and `sv` is the probability that the walk survives.
The second tree starts with the single deleted neighbour `u₀`, so that the top also has `d` slots. The neighbour
is restored at the end by `one_sub_occ_mul_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ} {ℓ : V → ℝ}

/-! ## Orders for each word -/

/-- The query at the word `w`, with the orders `T`. -/
def run (G : SimpleGraph V) : (List V → Ord V) → St V → List V → St V
  | _, Q, [] => Q
  | T, Q, u :: w => run G (fun w' => T (u :: w')) (child G (T []) Q u) w

theorem run_snoc (w : List V) (u : V) : ∀ (T : List V → Ord V) (Q : St V),
    run G T Q (w ++ [u]) = child G (T w) (run G T Q w) u := by
  induction w with
  | nil => intro T Q; rfl
  | cons v w ih => intro T Q; exact ih (fun w' => T (v :: w')) (child G (T []) Q v)

/-- The same orders from a smaller deleted set keep the deleted sets smaller. -/
theorem run_compare (w : List V) : ∀ (T : List V → Ord V) (Q Q' : St V), Q.2 = Q'.2 → Q'.1 ⊆ Q.1 →
    (run G T Q w).2 = (run G T Q' w).2 ∧ (run G T Q' w).1 ⊆ (run G T Q w).1 := by
  induction w with
  | nil => intro T Q Q' h1 h2; exact ⟨h1, h2⟩
  | cons v w ih =>
    intro T Q Q' h1 h2
    refine ih _ _ _ rfl fun x hx => ?_
    rw [mem_child] at hx ⊢
    rw [h1]
    exact hx.imp_left fun h => h2 h

/-- The probability that the walk with the orders `T` survives `k` steps. -/
def sv (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) : ℕ → (List V → Ord V) → St V → ℝ
  | 0, _, Q => if Live ℓ Q then 1 else 0
  | k + 1, T, Q => if Live ℓ Q then
      (∑ u ∈ slots G Q, sv G d ℓ k (fun w => T (u :: w)) (child G (T []) Q u)) / d else 0

theorem sv_nonneg : ∀ (k : ℕ) (T : List V → Ord V) (Q : St V), 0 ≤ sv G d ℓ k T Q
  | 0, _, Q => by rw [sv]; split_ifs <;> norm_num
  | k + 1, T, Q => by
    rw [sv]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun u _ => sv_nonneg k _ _) (Nat.cast_nonneg d)
    · exact le_rfl

theorem sv_dead {Q : St V} (h : ¬Live ℓ Q) (T : List V → Ord V) : ∀ k, sv G d ℓ k T Q = 0
  | 0 => ite_eq_right h
  | _ + 1 => ite_eq_right h

/-- Some order is at least as good as the average. -/
theorem exists_order (hΩ : IsOrd Ω) (k : ℕ) (Q : St V) : ∃ ρ : Ord V, Z G Ω ℓ (k + 1) Q ≤
    ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * Z G Ω ℓ k (child G ρ Q u) := by
  obtain ⟨ρ, -, h⟩ := Finset.exists_max_image (univ : Finset (Ord V))
    (fun ρ => ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * Z G Ω ℓ k (child G ρ Q u))
    Finset.univ_nonempty
  refine ⟨ρ, ?_⟩
  rw [Z, Zg_succ_slots]
  exact ord_sum_le hΩ _ fun ρ' => h ρ' (mem_univ _)

/-- The walk with suitable orders survives at least as often as the square of the derivative mass. -/
theorem exists_orders {c : ℝ} (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) : ∀ (k : ℕ) (Q : St V), Nontop G Q →
      ∃ T : List V → Ord V, Z G Ω ℓ k Q ^ 2 ≤ sv G d ℓ k T Q
  | 0, Q, _ => by
    refine ⟨fun _ => Fintype.equivFin V, ?_⟩
    rw [Z, Zg, sv]
    split_ifs <;> norm_num
  | k + 1, Q, hQ => by
    by_cases hl : Live ℓ Q
    swap
    · refine ⟨fun _ => Fintype.equivFin V, ?_⟩
      rw [Z, Zg_dead hl, sv_dead hl]
      norm_num
    obtain ⟨ρ, hρ⟩ := exists_order (G := G) (ℓ := ℓ) hΩ k Q
    have ih : ∀ u, ∃ T : List V → Ord V, u ∈ slots G Q →
        Z G Ω ℓ k (child G ρ Q u) ^ 2 ≤ sv G d ℓ k T (child G ρ Q u) := fun u => by
      by_cases hu : u ∈ slots G Q
      · obtain ⟨T, hT⟩ := exists_orders hc hS hΩ hF k (child G ρ Q u)
          (child_nontop ρ Q (Finset.mem_filter.1 hu).1)
        exact ⟨T, fun _ => hT⟩
      · exact ⟨fun _ => ρ, fun h => absurd h hu⟩
    choose T hT using ih
    refine ⟨fun w => match w with | [] => ρ | u :: w => T u w, ?_⟩
    rw [sv, ite_eq_left hl]
    calc Z G Ω ℓ (k + 1) Q ^ 2
        ≤ (∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * Z G Ω ℓ k (child G ρ Q u)) ^ 2 :=
          pow_le_pow_left₀ (Z_nonneg hΩ _ _) hρ 2
      _ ≤ (∑ u ∈ slots G Q, Z G Ω ℓ k (child G ρ Q u) ^ 2) / d := (hF ρ Q hQ).square hc hS _
      _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => hT u hu)
          (Nat.cast_nonneg d)

/-! ## Comparison of two trees with the same orders -/

theorem par_superset {ι : Type} {l : ℝ} {s t : Finset ι} {q : ι → ℝ} (hst : s ⊆ t)
    (h : ∀ i ∈ t, i ∉ s → q i = 0) : par l s q = par l t q := by
  have : ∏ i ∈ s, (1 - q i) = ∏ i ∈ t, (1 - q i) :=
    Finset.prod_subset hst fun i hi hs => by rw [h i hi hs, sub_zero]
  simp only [par, this]

theorem cut_eq_zero {A : Finset V} {v : V} (h : ¬Live ℓ (A, v)) : cut ℓ A v = 0 := by
  unfold cut
  split_ifs with h1
  · rfl
  · by_contra h2; exact h ⟨h1, h2⟩

theorem exists_message (h1 : TreeComparison) (h2 : WeitzRecursion) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (ℓ h : V → ℝ) (γ : ℝ),
      Sys G d ℓ 1 → Sys G d (fld ℓ h) 1 → 0 ≤ γ → (∀ v, |h v| ≤ γ) →
      ∀ (Q Q' : St V), Q.2 = Q'.2 → Q'.1 ⊆ Q.1 → Nontop G Q' → ∀ (T : List V → Ord V) (k : ℕ), 1 ≤ k →
        |msg d (pr G (fld ℓ h) Q) - msg d (pr G ℓ Q')| ≤
          C * (1 / √(k : ℝ) + k * γ + √(1 - sv G d (fld ℓ h) k T Q)) := by
  obtain ⟨C, hC, hT⟩ := h1
  refine ⟨C, hC, ?_⟩
  intro V _ _ G d ℓ h γ hS hS' hγ hh Q Q' hQ1 hQ2 hQ' T k hk
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have hcmp := fun w => run_compare (G := G) w T Q Q' hQ1 hQ2
  set q1 := run G T Q with hq1
  set q2 := run G T Q' with hq2
  have hs1 : ∀ w u, q1 (w ++ [u]) = child G (T w) (q1 w) u := fun w u => run_snoc w u T Q
  have hs2 : ∀ w u, q2 (w ++ [u]) = child G (T w) (q2 w) u := fun w u => run_snoc w u T Q'
  have hlive : ∀ w, Live (fld ℓ h) (q1 w) → Live ℓ (q2 w) := fun w hw => by
    rw [live_fld] at hw
    exact ⟨fun hm => hw.1 ((hcmp w).1 ▸ (hcmp w).2 hm), (hcmp w).1 ▸ hw.2⟩
  have hslots : ∀ w, slots G (q1 w) ⊆ slots G (q2 w) := fun w u hu => by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨(hcmp w).1 ▸ h3, fun h5 => h4 ((hcmp w).2 h5)⟩
  set D : List V → Finset V := fun w => if Nontop G (q2 w) then slots G (q2 w) else ∅ with hD
  set Bad : List V → Prop := fun w =>
    ¬Nontop G (q2 w) ∨ (Live ℓ (q2 w) ∧ ¬Live (fld ℓ h) (q1 w)) with hBad
  have hDc : ∀ w, (D w).card ≤ d := fun w => by
    simp only [hD]
    split_ifs with hw
    · exact card_slots_nontop hS.degree_le hw
    · simp
  have hmain := hT d hS.two_le V D ((hDc _).trans (Nat.le_succ d)) (fun w _ => hDc w)
    (fun w => cut (fld ℓ h) (q1 w).1 (q1 w).2) (fun w => cut ℓ (q2 w).1 (q2 w).2)
    (fun w => pr G (fld ℓ h) (q1 w)) (fun w => pr G ℓ (q2 w)) Bad k γ hk hγ
    (fun w => ⟨cut_nonneg hS'.nonneg _ _, (cut_le hS'.nonneg _ _).trans (hS'.le_lamC _),
      cut_nonneg hS.nonneg _ _, (cut_le hS.nonneg _ _).trans (hS.le_lamC _)⟩)
    (fun w => ⟨pr_nonneg hS'.nonneg _, pr_le_qMax h2 hS' _, pr_nonneg hS.nonneg _,
      pr_le_qMax h2 hS _⟩) ?_
  · have hstop : ∀ (k : ℕ) (w : List V), Nontop G (q2 w) →
        stopM d D Bad k w ≤ 1 - sv G d (fld ℓ h) k (fun w' => T (w ++ w')) (q1 w) := by
      intro k
      induction k with
      | zero =>
        intro w hw
        rw [stopM, sv]
        by_cases hl : Live (fld ℓ h) (q1 w)
        · rw [ite_eq_right (by simp only [hBad]; tauto), ite_eq_left hl]; norm_num
        · rw [ite_eq_right hl]; split_ifs <;> norm_num
      | succ k ih =>
        intro w hw
        rw [stopM]
        split_ifs with hb
        · rw [sv_dead (hb.resolve_left (not_not.2 hw)).2]; norm_num
        have hDw : D w = slots G (q2 w) := ite_eq_left hw
        have hterm : ∀ i ∈ slots G (q2 w), stopM d D Bad k (w ++ [i]) ≤
            1 - sv G d (fld ℓ h) k (fun w' => T (w ++ i :: w')) (child G (T w) (q1 w) i) := by
          intro i hi
          have := ih (w ++ [i]) (by
            rw [hs2]; exact child_nontop _ _ (Finset.mem_filter.1 hi).1)
          simpa only [hs1, List.append_assoc, List.singleton_append] using this
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        have hcard : ((slots G (q2 w)).card : ℝ) ≤ d := by
          exact_mod_cast card_slots_nontop hS.degree_le hw
        have hnn : ∀ i, 0 ≤ sv G d (fld ℓ h) k (fun w' => T (w ++ i :: w'))
            (child G (T w) (q1 w) i) := fun i => sv_nonneg _ _ _
        rw [hDw]
        by_cases hl : Live (fld ℓ h) (q1 w)
        · rw [sv, ite_eq_left hl, div_le_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
          have := Finset.sum_le_sum_of_subset_of_nonneg (hslots w) fun i _ _ => hnn i
          simp only [List.append_nil] at this ⊢
          linarith
        · rw [sv_dead hl, div_le_iff₀ hd]
          have := Finset.sum_nonneg fun i (_ : i ∈ slots G (q2 w)) => hnn i
          linarith
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have h3 := Real.sqrt_le_sqrt (hstop k [] hQ')
    exact add_le_add le_rfl h3
  · intro w _ hnb
    have hb := hnb w (List.prefix_refl w)
    simp only [hBad, not_or, not_not, not_and] at hb
    have hDw : D w = slots G (q2 w) := ite_eq_left hb.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [hs1, hDw]
      rw [pr_eq_par h2 hS'.nonneg (T w) (q1 w)]
      refine par_superset (hslots w) fun i hi hi' => pr_dead (child_dead ?_)
      by_contra hcon
      exact hi' (Finset.mem_filter.2 ⟨(hcmp w).1 ▸ (Finset.mem_filter.1 hi).1, hcon⟩)
    · simp only [hs2, hDw]
      exact pr_eq_par h2 hS.nonneg (T w) (q2 w)
    · by_cases hl : Live (fld ℓ h) (q1 w)
      · right
        have hl2 := hlive w hl
        have hl1 := live_fld.1 hl
        have e1 : cut (fld ℓ h) (q1 w).1 (q1 w).2 = ℓ (q1 w).2 * Real.exp (h (q1 w).2) :=
          ite_eq_right hl1.1
        have e2 : cut ℓ (q2 w).1 (q2 w).2 = ℓ (q1 w).2 := by
          rw [cut, ite_eq_right hl2.1, (hcmp w).1]
        have hp : 0 < ℓ (q1 w).2 := lt_of_le_of_ne (hS.nonneg _) (Ne.symm hl1.2)
        simp only [e1, e2]
        refine ⟨mul_pos hp (Real.exp_pos _), hp, ?_⟩
        rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp, add_sub_cancel_left]
        exact hh _
      · left
        exact ⟨cut_eq_zero hl, cut_eq_zero fun hl2 => hl (hb.2 hl2)⟩

/-! ## Restoring a deleted neighbour -/

/-- The occupation probability at `v` is at least the probability that `u` is vacant times the occupation
probability at `v` after the deletion of `u`. -/
theorem one_sub_occ_mul_le (hℓ : ∀ v, 0 ≤ ℓ v) (u v : V) :
    (1 - occ (hc G ℓ) u) * occ (hc G (cut ℓ {u})) v ≤ occ (hc G ℓ) v := by
  have hw : ∀ σ, hcW G (cut ℓ {u}) σ = if σ u = true then 0 else hcW G ℓ σ := fun σ => by
    unfold hcW
    by_cases hi : Indep G σ
    · simp only [ite_eq_left hi]
      split_ifs with hu
      · exact Finset.prod_eq_zero (mem_univ u) (by simp [hu, cut])
      · refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : x = u
        · subst hx; simp [hu]
        · simp [cut, hx]
    · simp only [ite_eq_right hi, ite_self]
  have hZ := sum_hcW_pos G hℓ
  have hZ' := sum_hcW_pos G (cut_nonneg hℓ {u})
  have e1 : 1 - occ (hc G ℓ) u = (∑ σ, hcW G (cut ℓ {u}) σ) / ∑ σ, hcW G ℓ σ := by
    rw [eq_div_iff hZ.ne', sub_mul, one_mul, occ_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hw, hc, gibbs]
    split_ifs
    · rw [div_mul_cancel₀ _ hZ.ne', sub_self]
    · rw [zero_mul, sub_zero]
  rw [e1, occ_eq_sum, occ_eq_sum, div_mul_eq_mul_div, div_le_iff₀ hZ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with h1
  · rw [hc, gibbs, hc, gibbs, mul_div_cancel₀ _ hZ'.ne', div_mul_cancel₀ _ hZ.ne', hw]
    split_ifs
    · exact hcW_nonneg G hℓ σ
    · exact le_rfl
  · simp

/-! ## The bound -/

/-- A field of size `r / 2` keeps activities `e^{-r} λ_c` below `λ_c`. -/
theorem sys_fld {r : ℝ} (hr : 0 ≤ r) (hS : Sys G d ℓ (Real.exp (-r))) {h : V → ℝ}
    (hh : ∀ v, |h v| ≤ r / 2) : Sys G d (fld ℓ h) 1 where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg v := mul_nonneg (hS.nonneg v) (Real.exp_pos _).le
  le v := by
    have h1 : Real.exp (h v) ≤ Real.exp r := Real.exp_le_exp.2 (by linarith [(abs_le.1 (hh v)).2])
    calc fld ℓ h v ≤ Real.exp (-r) * lamC d * Real.exp r :=
          mul_le_mul (hS.le v) h1 (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (lamC_pos hS.two_le).le)
      _ = 1 * lamC d := by
          rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem sys_one {r : ℝ} (hr : 0 ≤ r) (hS : Sys G d ℓ (Real.exp (-r))) : Sys G d ℓ 1 :=
  hS.mono (Real.exp_le_one_iff.2 (by linarith))

/-- `tanh` is a contraction, in the form needed for messages. -/
theorem sub_le_artanh_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    b - a ≤ Real.artanh b - Real.artanh a := by
  have hm : MonotoneOn (fun x => Real.artanh x - x) (Set.Icc a b) := by
    have hd : ∀ x ∈ Set.Icc a b,
        HasDerivAt (fun x => Real.artanh x - x) (1 / (1 - x ^ 2) - 1) x := by
      intro x hx
      have h0 : 0 ≤ x := ha.trans hx.1
      have h1 : x < 1 := hx.2.trans_lt hb
      have hp : 0 < 1 + x := by linarith
      have hq : 0 < 1 - x := by linarith
      refine HasDerivAt.sub ?_ (hasDerivAt_id x)
      have e : Real.artanh =ᶠ[nhds x] fun y => 1 / 2 * (Real.log (1 + y) - Real.log (1 - y)) := by
        filter_upwards [Ioo_mem_nhds (show -1 < x by linarith) h1] with y hy
        rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩,
          Real.log_div (by linarith [hy.1]) (by linarith [hy.2])]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have h2 := ((hasDerivAt_id x).const_add 1).log hp.ne'
      have h3 := ((hasDerivAt_id x).const_sub 1).log hq.ne'
      refine ((h2.sub h3).const_mul (1 / 2)).congr_deriv ?_
      have h4 : 1 - x ^ 2 ≠ 0 := by nlinarith
      simp only [id]
      field_simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have h0 : 0 ≤ x := ha.trans hx'.1
    have h1 : x < 1 := hx'.2.trans_lt hb
    rw [(hd x hx').deriv, sub_nonneg, le_div_iff₀ (by nlinarith)]
    nlinarith
  have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

theorem sqrt_sub_le_msg {p q : ℝ} (hp1 : p < 1) :
    √(d * p) - √(d * q) ≤ |msg d p - msg d q| := by
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d), ← mul_sub, msg, msg,
    ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rcases le_total √q √p with h | h
  · exact (sub_le_artanh_sub (Real.sqrt_nonneg _) h
      (by rw [Real.sqrt_lt' one_pos]; simpa using hp1)).trans (le_abs_self _)
  · exact (sub_nonpos.2 h).trans (abs_nonneg _)

/-- The scale estimates used in `interior`. -/
theorem interior_scales (M : ℝ) : ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ T →
    1 / √(KB t : ℝ) ≤ del t ^ 2 ∧ KB t * (rt t / 2) ≤ del t ^ 2 ∧ M * del t ≤ 1 ∧
      1 ≤ KB t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and (le_mul_del_pow 101 one_pos)
    (del_le_of_small (show (0 : ℝ) < 1 / (|M| + 1) by positivity))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨h4, h5⟩ := h3 t h0 hT
  have ht1 := hT.trans h2
  have hd := del_pos h0 ht1
  have hd1 := del_le_one h0 ht1
  have hK := le_KB t
  have hKi : 1 ≤ (del t)⁻¹ ^ 100 := one_le_pow₀ (one_le_del_inv h0 ht1)
  refine ⟨?_, ?_, ?_, by exact_mod_cast hKi.trans hK⟩
  · have h6 : (del t)⁻¹ ^ 50 ≤ √(KB t : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]
      exact hK
    have h7 : (0 : ℝ) < (del t)⁻¹ ^ 50 := by positivity
    calc 1 / √(KB t : ℝ) ≤ 1 / (del t)⁻¹ ^ 50 := one_div_le_one_div_of_le h7 h6
      _ = del t ^ 50 := by rw [inv_pow, one_div, inv_inv]
      _ ≤ del t ^ 2 := del_pow_le_del_pow h0 ht1 (by norm_num)
  · calc KB t * (rt t / 2) ≤ 2 * (del t)⁻¹ ^ 100 * (rt t / 2) :=
          mul_le_mul_of_nonneg_right (KB_le h0 ht1) (by have := rt_pos h0 ht1; linarith)
      _ = (del t)⁻¹ ^ 100 * t * del t := by rw [rt]; ring
      _ ≤ (del t)⁻¹ ^ 100 * (1 * del t ^ 101) * del t := by gcongr
      _ = del t ^ 2 := by
          rw [one_mul, show del t ^ 101 = del t ^ 100 * del t from pow_succ _ _, ← mul_assoc,
            ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, one_mul, sq]
  · have h6 : 0 < |M| + 1 := by positivity
    rw [le_div_iff₀ h6] at h5
    nlinarith [le_abs_self M]

theorem one_sub_le_mul {o y a b δ : ℝ} (ho : o ≤ a) (hy : 1 - b ≤ y) (hy0 : 0 ≤ y) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (h : a + b ≤ δ) : 1 - δ ≤ (1 - o) * y := by
  have h1 : (1 - a) * y ≤ (1 - o) * y := mul_le_mul_of_nonneg_right (by linarith) hy0
  have h2 : (1 - a) * (1 - b) ≤ (1 - a) * y := mul_le_mul_of_nonneg_left hy (by linarith)
  nlinarith [mul_nonneg ha hb]

/-- **The interior marginal bound (9.3).** -/
theorem interior (h1 : TreeComparison) (h2 : WeitzRecursion) (h4 : SquaredContraction) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
      (ℓ h : V → ℝ) (Ω : V → Ord V → ℝ) (t : ℝ), 0 < t → t ≤ T → (del t)⁻¹ ^ 2 < (d : ℝ) →
      Sys G d ℓ (Real.exp (-rt t)) → IsOrd Ω → (∀ v, |h v| ≤ rt t / 2) → ∀ Q : St V, Nontop G Q →
        1 - del t ^ 6 < Z G Ω (fld ℓ h) (KB t) Q ^ 2 → (1 - del t) / d ≤ occ (hc G ℓ) Q.2 := by
  obtain ⟨C, hC, hM⟩ := exists_message h1 h2
  obtain ⟨c, hc0, -, hF⟩ := exists_stepFacts h2 h4
  set B := √(2 / c) with hB
  obtain ⟨T, hT0, hT1, hT⟩ := interior_scales (16 + 2 * B + 6 * C)
  refine ⟨T, hT0, hT1, ?_⟩
  intro V _ _ G d ℓ h Ω t h0 htT hdδ hS hΩ hh Q hQ hZ
  obtain ⟨e1, e2, e3, e4⟩ := hT t h0 htT
  have ht1 := htT.trans hT1
  have hδ := del_pos h0 ht1
  have hδ1 := del_le_one h0 ht1
  have hr := rt_pos h0 ht1
  have hSf := sys_fld hr.le hS hh
  have hS1 := sys_one hr.le hS
  have hFf := hF V G d (fld ℓ h) hSf
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set δ := del t with hδd
  -- the tilted query marginal
  set p := pr G (fld ℓ h) Q with hp
  have hp0 : 0 ≤ p := pr_nonneg hSf.nonneg Q
  have hZ0 := Z_nonneg (G := G) (ℓ := fld ℓ h) hΩ (KB t) Q
  have hZ1 : Z G Ω (fld ℓ h) (KB t) Q ≤ 1 := Z_le_one hc0.le hSf hΩ hFf hQ _
  have hdp : (d * p - 1) ^ 2 ≤ (B * δ ^ 3) ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, KB t = k + 1 := ⟨KB t - 1, by omega⟩
    obtain ⟨ρ, hρ⟩ := exists_order (G := G) (ℓ := fld ℓ h) hΩ k Q
    rw [← hk] at hρ
    have h5 : ∑ u ∈ slots G Q, Kc G (fld ℓ h) Q (child G ρ Q u) *
        Z G Ω (fld ℓ h) k (child G ρ Q u) ≤
        ∑ u ∈ slots G Q, Kc G (fld ℓ h) Q (child G ρ Q u) :=
      Finset.sum_le_sum fun u hu => mul_le_of_le_one_right (Kc_nonneg _ _)
        (Z_le_one hc0.le hSf hΩ hFf (child_nontop _ _ (Finset.mem_filter.1 hu).1) _)
    have h6 := (hFf ρ Q hQ).deficit
    have h7 := (hFf ρ Q hQ).compare
    have h8 : 0 ≤ 1 - fld ℓ h Q.2 / lamC d := by
      rw [sub_nonneg, div_le_one (lamC_pos hS.two_le)]; exact hSf.le_lamC _
    have h9 : c * (d * p - 1) ^ 2 ≤ 2 * δ ^ 6 := by nlinarith [mul_nonneg hc0.le h8]
    have hB2 : B ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
    rw [mul_pow, hB2, div_mul_eq_mul_div, le_div_iff₀ hc0]
    calc (d * p - 1) ^ 2 * c = c * (d * p - 1) ^ 2 := mul_comm _ _
      _ ≤ 2 * δ ^ 6 := h9
      _ = 2 * (δ ^ 3) ^ 2 := by ring
  have hdp' : 1 - B * δ ^ 3 ≤ d * p := by
    have := (abs_le.1 (abs_le_of_sq_le_sq hdp (by positivity))).1
    linarith
  have hx : 1 - B * δ ^ 3 ≤ √(d * p) := by
    have hnn : 0 ≤ d * p := by positivity
    have hsq := Real.sq_sqrt hnn
    have hs0 := Real.sqrt_nonneg (d * p)
    have hBδ : 0 ≤ B * δ ^ 3 := by positivity
    by_cases hone : √(d * p) ≤ 1
    · nlinarith
    · linarith
  -- the second tree
  obtain ⟨u₀, hu₀, hadj⟩ := hQ
  obtain ⟨S, hST⟩ := exists_orders hc0.le hSf hΩ hFf (KB t) Q ⟨u₀, hu₀, hadj⟩
  have hmsg := hM V G d ℓ h (rt t / 2) hS1 hSf (by linarith) hh Q ({u₀}, Q.2) rfl
    (by simpa using hu₀) ⟨u₀, by simp, hadj⟩ S (KB t) e4
  set p2 := pr G ℓ ({u₀}, Q.2) with hp2
  have hp20 : 0 ≤ p2 := pr_nonneg hS1.nonneg _
  have hstop : √(1 - sv G d (fld ℓ h) (KB t) S Q) ≤ δ ^ 2 := by
    calc √(1 - sv G d (fld ℓ h) (KB t) S Q) ≤ √((δ ^ 3) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have : (δ ^ 3) ^ 2 = δ ^ 6 := by ring
            linarith)
      _ = δ ^ 3 := Real.sqrt_sq (by positivity)
      _ ≤ δ ^ 2 := del_pow_le_del_pow h0 ht1 (by norm_num)
  have hE : |msg d p - msg d p2| ≤ 3 * C * δ ^ 2 := by
    refine hmsg.trans ?_
    calc _ ≤ C * (δ ^ 2 + δ ^ 2 + δ ^ 2) := by gcongr
      _ = _ := by ring
  have hp1 : p < 1 := by
    refine (pr_le_odds h2 hSf.nonneg Q).trans_lt ?_
    have := hSf.nonneg Q.2
    rw [div_lt_one (by linarith)]; linarith
  have hx2 : 1 - (B + 3 * C) * δ ^ 2 ≤ √(d * p2) := by
    have h5 := sqrt_sub_le_msg (d := d) (q := p2) hp1
    have h6 : B * δ ^ 3 ≤ B * δ ^ 2 :=
      mul_le_mul_of_nonneg_left (del_pow_le_del_pow h0 ht1 (by norm_num)) hB0
    linarith
  have hdp2 : 1 - 2 * ((B + 3 * C) * δ ^ 2) ≤ d * p2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ d * p2 by positivity)
    nlinarith [sq_nonneg (√(d * p2) - 1)]
  -- restoring the neighbour
  have h5 := one_sub_occ_mul_le (G := G) hS1.nonneg u₀ Q.2
  have hocc : occ (hc G ℓ) u₀ ≤ 16 * δ ^ 2 := by
    have h6 : occ (hc G ℓ) u₀ = pr G ℓ (∅, u₀) := by
      have h7 : cut ℓ ∅ = ℓ := by funext v; simp [cut]
      rw [pr, h7]
    have h7 := d_mul_pr_le h2 hS1 (∅, u₀)
    rw [← h6] at h7
    have h8 : occ (hc G ℓ) u₀ ≤ 16 / d := by rw [le_div_iff₀ hd]; linarith
    refine h8.trans ?_
    rw [div_le_iff₀ hd]
    have h9 : 1 ≤ δ ^ 2 * d := by
      have := mul_lt_mul_of_pos_left hdδ (pow_pos hδ 2)
      rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow] at this
      exact this.le
    linarith
  have hsmall : 16 * δ ^ 2 + 2 * ((B + 3 * C) * δ ^ 2) ≤ δ := by
    calc _ = (16 + 2 * B + 6 * C) * δ * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right e3 hδ.le
      _ = δ := one_mul δ
  have hfin : 1 - δ ≤ (1 - occ (hc G ℓ) u₀) * (d * p2) := by
    have h6 : 0 ≤ 2 * ((B + 3 * C) * δ ^ 2) := by positivity
    exact one_sub_le_mul hocc hdp2 (by positivity) (by positivity) (by linarith) h6 hsmall
  rw [div_le_iff₀ hd]
  calc 1 - δ ≤ (1 - occ (hc G ℓ) u₀) * (d * p2) := hfin
    _ = (1 - occ (hc G ℓ) u₀) * p2 * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hd.le

end CriticalMixing.HardCoreUpper.High
