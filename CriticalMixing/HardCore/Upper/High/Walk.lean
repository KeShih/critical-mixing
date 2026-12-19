import CriticalMixing.HardCore.Upper.High.Paths

/-!
# The uniform walk with ordered deletions, summed over its orders

* `sum_unifOrd_lt_le`: the chord comparison. For `u ≠ v`, a uniform order puts `u` before `v` with
  probability at most `1/2`, by exchanging `u` and `v`.
* `av_IL_le_uw`: on an induced path no order deletes a later vertex, so such a path has its full weight
  `d ^ (-m)`. This holds for every order law.
* `uw_le_av_SL`: for uniform orders a path with a chord has at most half of its weight.

These two bounds replace the statement that, conditionally on the labels of a live induced prefix, the
earlier orders are still uniform. After them, orders do not occur any more.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Shared (IsInduced)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ} {ℓ : V → ℝ}

/-! ## The operator `uw` -/

instance : Nonempty (Ord V) := ⟨Fintype.equivFin V⟩

theorem unifOrd_isOrd : IsOrd (unifOrd (V := V)) := fun v => by
  refine ⟨fun ρ => by unfold unifOrd; positivity, ?_⟩
  simp only [unifOrd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero)

theorem child_nontop (ρ : Ord V) (Q : St V) {u : V} (hu : u ∈ G.neighborFinset Q.2) :
    Nontop G (child G ρ Q u) :=
  ⟨Q.2, by simp [child], ((SimpleGraph.mem_neighborFinset _ _ _).1 hu).symm⟩

theorem mem_child {ρ : Ord V} {Q : St V} {u v : V} :
    v ∈ (child G ρ Q u).1 ↔ v ∈ Q.1 ∨ v = Q.2 ∨ (G.Adj Q.2 v ∧ ρ v < ρ u) := by
  simp only [child, mem_union, mem_insert, mem_filter, SimpleGraph.mem_neighborFinset]

/-- Only live nontop queries matter after one step. -/
theorem uw_mono_live (hΩ : IsOrd Ω) {g g' : St V → ℝ}
    (h : ∀ Q, Live ℓ Q → Nontop G Q → g Q ≤ g' Q) (Q : St V) : uw G d Ω ℓ g Q ≤ uw G d Ω ℓ g' Q := by
  refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ ((hΩ _).nonneg ρ)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (Nat.cast_nonneg d)
  split_ifs with hl
  · exact h _ hl (child_nontop ρ Q hu)
  · exact le_rfl

theorem uw_mono (hΩ : IsOrd Ω) {g g' : St V → ℝ} (h : ∀ Q, g Q ≤ g' Q) (Q : St V) :
    uw G d Ω ℓ g Q ≤ uw G d Ω ℓ g' Q := uw_mono_live hΩ (fun Q _ _ => h Q) Q

theorem uw_iter_mono (hΩ : IsOrd Ω) {g g' : St V → ℝ} (h : ∀ Q, g Q ≤ g' Q) (n : ℕ) (Q : St V) :
    (uw G d Ω ℓ)^[n] g Q ≤ (uw G d Ω ℓ)^[n] g' Q := by
  induction n generalizing g g' with
  | zero => exact h Q
  | succ n ih => exact ih (uw_mono hΩ h)

/-- After at least one step only live nontop queries matter. -/
theorem uw_iter_mono_live (hΩ : IsOrd Ω) {g g' : St V → ℝ}
    (h : ∀ Q, Live ℓ Q → Nontop G Q → g Q ≤ g' Q) (n : ℕ) (Q : St V) :
    (uw G d Ω ℓ)^[n + 1] g Q ≤ (uw G d Ω ℓ)^[n + 1] g' Q :=
  uw_iter_mono hΩ (uw_mono_live hΩ h) n Q

theorem uw_add (g g' : St V → ℝ) :
    uw G d Ω ℓ (fun Q => g Q + g' Q) = fun Q => uw G d Ω ℓ g Q + uw G d Ω ℓ g' Q := by
  funext Q
  simp only [uw, ← Finset.sum_add_distrib, ← mul_add, ← add_div]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

theorem uw_mul_left (c : ℝ) (g : St V → ℝ) :
    uw G d Ω ℓ (fun Q => c * g Q) = fun Q => c * uw G d Ω ℓ g Q := by
  funext Q
  simp only [uw, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

theorem uw_iter_add (g g' : St V → ℝ) (n : ℕ) :
    (uw G d Ω ℓ)^[n] (fun Q => g Q + g' Q) =
      fun Q => (uw G d Ω ℓ)^[n] g Q + (uw G d Ω ℓ)^[n] g' Q := by
  induction n generalizing g g' with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, uw_add, ih]

theorem uw_iter_mul_left (c : ℝ) (g : St V → ℝ) (n : ℕ) :
    (uw G d Ω ℓ)^[n] (fun Q => c * g Q) = fun Q => c * (uw G d Ω ℓ)^[n] g Q := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, uw_mul_left, ih]

theorem uw_iter_zero (n : ℕ) : (uw G d Ω ℓ)^[n] (fun _ => 0) = fun _ => 0 := by
  have := uw_iter_mul_left (G := G) (d := d) (Ω := Ω) (ℓ := ℓ) 0 (fun _ => 0) n
  simpa using this

theorem uw_iter_sum {ι : Type} (s : Finset ι) (g : ι → St V → ℝ) (n : ℕ) (Q : St V) :
    (uw G d Ω ℓ)^[n] (fun Q => ∑ i ∈ s, g i Q) Q = ∑ i ∈ s, (uw G d Ω ℓ)^[n] (g i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [uw_iter_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, uw_iter_add, ih]

theorem uw_iter_nonneg (hΩ : IsOrd Ω) {g : St V → ℝ} (h : ∀ Q, 0 ≤ g Q) (n : ℕ) (Q : St V) :
    0 ≤ (uw G d Ω ℓ)^[n] g Q := by
  have := uw_iter_mono (G := G) (d := d) (ℓ := ℓ) hΩ h n Q
  rwa [uw_iter_zero] at this

/-- A field does not change which queries are live. -/
theorem live_fld {h : V → ℝ} {Q : St V} : Live (fld ℓ h) Q ↔ Live ℓ Q := by
  simp [Live, fld, Real.exp_ne_zero]

theorem uw_fld (h : V → ℝ) : uw G d Ω (fld ℓ h) = uw G d Ω ℓ := by
  funext g Q
  simp only [uw, live_fld]

/-! ## The chord comparison -/

/-- A uniform order puts `u` before `v` with probability at most one half. -/
theorem sum_unifOrd_lt_le {u v : V} (huv : u ≠ v) (x : V) :
    ∑ ρ : Ord V, unifOrd x ρ * (if ρ u < ρ v then 1 else 0) ≤ 1 / 2 := by
  have h1 : ∑ ρ : Ord V, unifOrd x ρ * (if ρ u < ρ v then (1 : ℝ) else 0) =
      ∑ ρ : Ord V, unifOrd x ρ * (if ρ v < ρ u then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap u v) (Equiv.refl _)) _ _ fun ρ => ?_
    simp [unifOrd, Equiv.equivCongr]
  have h2 : ∑ ρ : Ord V, unifOrd x ρ * (if ρ u < ρ v then (1 : ℝ) else 0) +
      ∑ ρ : Ord V, unifOrd x ρ * (if ρ v < ρ u then (1 : ℝ) else 0) ≤ 1 := by
    refine le_trans ?_ (unifOrd_isOrd x).sum_eq_one.le
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ρ _ => ?_
    have h0 := (unifOrd_isOrd x).nonneg ρ
    rcases lt_trichotomy (ρ u) (ρ v) with h | h | h
    · simp [h, h.not_gt]
    · exact absurd (ρ.injective h) huv
    · simp [h, h.not_gt]
  linarith

/-! ## Induced paths have full weight -/

/-- The first step of an induced path is live, and the rest is an induced path from the child, for
every order. -/
theorem IL_child {ρ : Ord V} {Q : St V} {u : V} {l : List V} (h : IL G ℓ Q.1 Q.2 (u :: l)) :
    u ∈ G.neighborFinset Q.2 ∧ Live ℓ (child G ρ Q u) ∧
      IL G ℓ (child G ρ Q u).1 (child G ρ Q u).2 l := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hadj, ⟨huA, hu0⟩, hxl, h3⟩ := SL_cons.1 h1
  obtain ⟨h4, h5⟩ := isInduced_cons_cons.1 h2
  refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).2 hadj, ⟨?_, hu0⟩, ⟨h3.1, h3.2.1, fun v hv => ?_⟩, h5⟩
  · rw [show (child G ρ Q u).2 = u from rfl, mem_child]
    rintro (h | h | h)
    · exact huA h
    · exact hadj.ne' h
    · exact lt_irrefl _ h.2
  · refine ⟨?_, (h3.2.2 v hv).2⟩
    rw [mem_child]
    rintro (h | h | h)
    · exact (h3.2.2 v hv).1 h
    · exact hxl (h ▸ hv)
    · exact h4 v hv h.1

/-- **Lower bound.** For every order law, the walk sees each induced path with its full weight. -/
theorem av_IL_le_uw (hΩ : IsOrd Ω) {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (m : ℕ) (Q : St V) :
    av d m (fun l => if IL G ℓ Q.1 Q.2 l then g (en Q.2 l) else 0) ≤
      (uw G d Ω ℓ)^[m] (fun Q' => g Q'.2) Q := by
  induction m generalizing Q with
  | zero => rw [av_zero, ite_eq_left IL_nil]; exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set c := av d (m + 1) fun l => if IL G ℓ Q.1 Q.2 l then g (en Q.2 l) else 0 with hc
    calc c = ∑ ρ, Ω Q.2 ρ * c := by rw [← Finset.sum_mul, (hΩ _).sum_eq_one, one_mul]
      _ ≤ _ := ?_
    refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ ((hΩ _).nonneg ρ)
    rw [hc, av_succ]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset Q.2)) fun u _ hu => ?_]
    · refine Finset.sum_le_sum fun u hu => ?_
      split_ifs with hl
      · refine le_trans (av_mono fun l _ => ?_) (ih (child G ρ Q u))
        split_ifs with h1 h2 h2
        · rw [en_cons]; exact le_rfl
        · exact absurd (IL_child h1).2.2 h2
        · exact hg _
        · exact le_rfl
      · refine le_of_eq ?_
        rw [av_congr (F' := fun _ => 0) fun l _ => ite_eq_right fun h => hl (IL_child h).2.1]
        simp [av]
    · rw [av_congr (F' := fun _ => 0) fun l _ => ite_eq_right fun h => hu (IL_child (ρ := Fintype.equivFin V) h).1]
      simp [av]

/-! ## Paths with a chord -/

/-- The weight factor: one for induced paths, one half for paths with a chord. -/
def kap (G : SimpleGraph V) (p : List V) : ℝ := if IsInduced G p then 1 else 1 / 2

theorem kap_le_one (p : List V) : kap G p ≤ 1 := by unfold kap; split_ifs <;> norm_num

theorem kap_nonneg (p : List V) : 0 ≤ kap G p := by unfold kap; split_ifs <;> norm_num

/-- If the rest is a live simple path from the child, then the whole path is simple and live, and every
later neighbour of the start comes after the first step in the order. -/
theorem SL_of_child {ρ : Ord V} {Q : St V} {u : V} {l : List V} (hu : u ∈ G.neighborFinset Q.2)
    (hl : Live ℓ (child G ρ Q u)) (h : SL G ℓ (child G ρ Q u).1 u l) :
    SL G ℓ Q.1 Q.2 (u :: l) ∧ ∀ v ∈ l, G.Adj Q.2 v → ρ u < ρ v := by
  have hu' : u ∉ (child G ρ Q u).1 := hl.1
  rw [mem_child] at hu'
  push Not at hu'
  have hv : ∀ v ∈ l, v ∉ Q.1 ∧ v ≠ Q.2 ∧ (G.Adj Q.2 v → ρ u ≤ ρ v) := fun v hv => by
    have := (h.2.2 v hv).1
    rw [mem_child] at this
    push Not at this
    exact this
  refine ⟨SL_cons.2 ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hu, ⟨hu'.1, hl.2⟩,
    fun hx => (hv _ hx).2.1 rfl, h.1, h.2.1, fun v hvl => ⟨(hv v hvl).1, (h.2.2 v hvl).2⟩⟩,
    fun v hvl hadj => lt_of_le_of_ne ((hv v hvl).2.2 hadj) fun he => ?_⟩
  have := ρ.injective he
  subst this
  exact (List.nodup_cons.1 h.1).1 hvl

/-- One step of the upper bound, for a fixed path. -/
theorem sum_child_le {g : ℝ} (hg : 0 ≤ g) (Q : St V) (u : V) (l : List V) :
    ∑ ρ : Ord V, unifOrd Q.2 ρ * (if u ∈ G.neighborFinset Q.2 ∧ Live ℓ (child G ρ Q u) ∧
        SL G ℓ (child G ρ Q u).1 u l then kap G (u :: l) * g else 0) ≤
      if SL G ℓ Q.1 Q.2 (u :: l) then kap G (Q.2 :: u :: l) * g else 0 := by
  have h0 := (unifOrd_isOrd Q.2).nonneg
  have h1 := (unifOrd_isOrd Q.2).sum_eq_one
  split_ifs with hS
  swap
  · refine (Finset.sum_eq_zero fun ρ _ => ?_).le
    rw [ite_eq_right fun h => hS (SL_of_child h.1 h.2.1 h.2.2).1, mul_zero]
  have hbound : ∀ c : ℝ, kap G (u :: l) * g ≤ c → 0 ≤ c →
      ∑ ρ : Ord V, unifOrd Q.2 ρ * (if u ∈ G.neighborFinset Q.2 ∧ Live ℓ (child G ρ Q u) ∧
        SL G ℓ (child G ρ Q u).1 u l then kap G (u :: l) * g else 0) ≤ c := fun c hc hc0 => by
    calc _ ≤ ∑ ρ : Ord V, unifOrd Q.2 ρ * c := by
          refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (h0 ρ)
          split_ifs <;> assumption
      _ = c := by rw [← Finset.sum_mul, h1, one_mul]
  by_cases hI : IsInduced G (Q.2 :: u :: l)
  · refine hbound _ ?_ (mul_nonneg (kap_nonneg _) hg)
    rw [kap, kap, ite_eq_left hI, ite_eq_left (isInduced_cons_cons.1 hI).2]
  have hk : kap G (Q.2 :: u :: l) = 1 / 2 := ite_eq_right hI
  rw [hk]
  by_cases hI' : IsInduced G (u :: l)
  swap
  · refine hbound _ ?_ (by positivity)
    rw [kap, ite_eq_right hI']
  rw [isInduced_cons_cons] at hI
  push Not at hI
  obtain ⟨v, hv, hadj⟩ : ∃ v ∈ l, G.Adj Q.2 v := by
    by_contra hcon
    push Not at hcon
    exact hI hcon hI'
  have huv : u ≠ v := by
    rintro rfl
    exact (List.nodup_cons.1 (SL_cons.1 hS).2.2.2.1).1 hv
  calc _ ≤ ∑ ρ : Ord V, (unifOrd Q.2 ρ * (if ρ u < ρ v then 1 else 0)) * g := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (h0 ρ)
        split_ifs with h2 h3 h3
        · exact mul_le_mul_of_nonneg_right (kap_le_one _) hg
        · exact absurd ((SL_of_child h2.1 h2.2.1 h2.2.2).2 v hv hadj) h3
        · simpa using hg
        · simp
    _ ≤ 1 / 2 * g := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_unifOrd_lt_le huv Q.2) hg

/-- **Upper bound.** For uniform orders, the walk sees a simple path with at most its full weight, and a
path with a chord with at most half of it. -/
theorem uw_le_av_SL {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (m : ℕ) (Q : St V) :
    (uw G d unifOrd ℓ)^[m] (fun Q' => g Q'.2) Q ≤
      av d m fun l => if SL G ℓ Q.1 Q.2 l then kap G (Q.2 :: l) * g (en Q.2 l) else 0 := by
  induction m generalizing Q with
  | zero =>
    rw [av_zero, ite_eq_left SL_nil, kap, ite_eq_left (isInduced_singleton G _), one_mul]
    exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine (uw_mono unifOrd_isOrd ih Q).trans ?_
    have e : ∀ ρ : Ord V, (∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then
        av d m (fun l => if SL G ℓ (child G ρ Q u).1 (child G ρ Q u).2 l then
          kap G ((child G ρ Q u).2 :: l) * g (en (child G ρ Q u).2 l) else 0) else 0) =
        (∑ u, ∑ l ∈ Ls V m, if u ∈ G.neighborFinset Q.2 ∧ Live ℓ (child G ρ Q u) ∧
          SL G ℓ (child G ρ Q u).1 u l then kap G (u :: l) * g (en u l) else 0) / (d : ℝ) ^ m := by
      intro ρ
      rw [Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ G.neighborFinset Q.2)]
      rw [Finset.sum_eq_zero (s := univ.filter fun u => ¬u ∈ G.neighborFinset Q.2), add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      · refine Finset.sum_congr rfl fun u hu => ?_
        split_ifs with hl
        · rw [av]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [hu, hl, true_and]
          rfl
        · simp [hl]
      · intro u hu
        rw [mem_filter] at hu
        simp [hu.2]
    simp only [uw, e]
    rw [av_succ]
    have e2 : ∀ u : V, av d m (fun l => if SL G ℓ Q.1 Q.2 (u :: l) then
        kap G (Q.2 :: u :: l) * g (en Q.2 (u :: l)) else 0) =
        (∑ l ∈ Ls V m, if SL G ℓ Q.1 Q.2 (u :: l) then
          kap G (Q.2 :: u :: l) * g (en u l) else 0) / (d : ℝ) ^ m := fun u => by
      simp only [av, en_cons]
    simp only [e2, ← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (Nat.cast_nonneg d)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun l _ => sum_child_le (hg _) Q u l

end CriticalMixing.HardCoreUpper.High
