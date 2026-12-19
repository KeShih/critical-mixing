import CriticalMixing.Ising.Lower.Tail
import Mathlib.Algebra.BigOperators.Field

/-!
# The second moment on a random lift

Summing over all lifts, the worm identity bounds the weight of the small even sets by the total two-point sum
(`small_le`), and deleting an edge bounds the weight of the large ones (`large_le`). Together they give a lift whose
second moment is at least a constant times `m L`, with `L` of order `√m`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

variable {s N : ℕ} [base : LiftBase]

/-- The sum of all two-point sums of a lift. -/
def Rr (t : ℝ) (ρ : Lift s N) : ℝ := wsum (liftGraph ρ) t fun _ _ => 1

lemma Rr_eq (t : ℝ) (ρ : Lift s N) : Rr t ρ =
    ∑ u, ∑ v, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset, if Par F u v then t ^ #F else 0 := by
  simp [Rr, wsum]

/-- Summing first over the lifts and then over the edge sets they contain. -/
lemma sum_lift_powerset (h : Lift s N → Finset (Sym2 (Fin s × Fin N)) → ℝ) :
    ∑ ρ, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset, h ρ F
      = ∑ F, ∑ ρ, if F ⊆ (liftGraph ρ).edgeFinset then h ρ F else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp

lemma sum_lift_wsum (t : ℝ) (φ : Lift s N → Finset (Sym2 (Fin s × Fin N)) → Fin s × Fin N → ℝ) :
    ∑ ρ, wsum (liftGraph ρ) t (φ ρ)
      = ∑ u, ∑ v, ∑ F, if Par F u v then
          t ^ #F * ∑ ρ, (if F ⊆ (liftGraph ρ).edgeFinset then φ ρ F v else 0) else 0 := by
  unfold wsum
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_lift_powerset]
  refine sum_congr rfl fun F _ => ?_
  split_ifs
  · rw [mul_sum]
    exact sum_congr rfl fun ρ _ => by split_ifs <;> simp
  · simp

lemma sum_Rr (t : ℝ) : ∑ ρ : Lift s N, Rr t ρ
    = ∑ u, ∑ v, ∑ F : Finset (Sym2 (Fin s × Fin N)), if Par F u v then t ^ #F * (tot F : ℝ) else 0 := by
  have h : ∀ F : Finset (Sym2 (Fin s × Fin N)),
      (∑ ρ : Lift s N, if F ⊆ (liftGraph ρ).edgeFinset then (1 : ℝ) else 0) = tot F := by
    intro F
    rw [tot, natCast_card_filter]
  unfold Rr
  rw [sum_lift_wsum]
  simp only [h]

/-- The free edges at `w` that end at a vertex met by `F`. -/
def hits (ρ : Lift s N) (F : Finset (Sym2 (Fin s × Fin N))) (w : Fin s × Fin N) : ℝ :=
  ∑ v, if ((liftGraph ρ).Adj v w ∧ s(v, w) ∉ F) ∧ 1 ≤ deg F v then 1 else 0

/-- Ends of degree at least two come from a free edge that hits the edge set. -/
lemma wsum_hits (t : ℝ) (L : ℕ) (ρ : Lift s N) : wsum (liftGraph ρ) t
      (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
    = t * wsum (liftGraph ρ) t (fun F w => ((L - (#F + 1) : ℕ) : ℝ) * hits ρ F w) := by
  refine (worm_identity (G := liftGraph ρ) t
    fun n d => if 2 ≤ d then ((L - n : ℕ) : ℝ) else 0).trans ?_
  refine congrArg (t * ·) (wsum_congr fun F _ w => ?_)
  rw [hits, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F
  · by_cases h' : 1 ≤ deg F v
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left ⟨h, h'⟩, mul_one]
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right fun h'' => h' h''.2, mul_zero]
  · rw [ite_eq_right h, ite_eq_right fun h'' => h h''.1, mul_zero]

lemma sum_hits (F : Finset (Sym2 (Fin s × Fin N))) (w : Fin s × Fin N) :
    ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then hits ρ F w else 0)
      = ((∑ v, #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧
        ((liftGraph ρ).Adj v w ∧ s(v, w) ∉ F) ∧ 1 ≤ deg F v} : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  simp_rw [natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  unfold hits
  by_cases h : F ⊆ (liftGraph ρ).edgeFinset
  · rw [ite_eq_left h]
    exact sum_congr rfl fun v _ => if_congr (by simp only [h, true_and]) rfl rfl
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun v _ => ite_eq_right fun h' => h h'.1).symm

lemma hits_le (L : ℕ) (F : Finset (Sym2 (Fin s × Fin N))) (w : Fin s × Fin N) :
    (N : ℝ) * ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then
        ((L - (#F + 1) : ℕ) : ℝ) * hits ρ F w else 0) ≤ 2 * L ^ 2 * tot F := by
  have h1 : ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then
        ((L - (#F + 1) : ℕ) : ℝ) * hits ρ F w else 0)
      = ((L - (#F + 1) : ℕ) : ℝ) * ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then hits ρ F w else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun ρ _ => by rw [mul_ite, mul_zero]
  rw [h1, sum_hits]
  have h3 := (count_hit F w).trans (Nat.mul_le_mul_right (tot F) (card_support_le F))
  generalize (∑ v, #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧
        ((liftGraph ρ).Adj v w ∧ s(v, w) ∉ F) ∧ 1 ≤ deg F v}) = c at h3 ⊢
  have h4 : (L - (#F + 1)) * #F ≤ L ^ 2 := by
    rcases Nat.lt_or_ge #F L with h | h
    · calc (L - (#F + 1)) * #F ≤ L * L := Nat.mul_le_mul (Nat.sub_le _ _) h.le
        _ = L ^ 2 := by ring
    · rw [show L - (#F + 1) = 0 by omega]; simp
  have h5 : N * ((L - (#F + 1)) * c) ≤ 2 * L ^ 2 * tot F := by
    calc N * ((L - (#F + 1)) * c) = (L - (#F + 1)) * (N * c) := by ring
      _ ≤ (L - (#F + 1)) * (2 * #F * tot F) := Nat.mul_le_mul_left _ h3
      _ = 2 * ((L - (#F + 1)) * #F) * tot F := by ring
      _ ≤ 2 * L ^ 2 * tot F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
  exact_mod_cast h5

/-- **Intersections**, averaged over the lifts. -/
theorem hit_le {t : ℝ} (ht : 0 ≤ t) (L : ℕ) :
    N * ∑ ρ : Lift s N, wsum (liftGraph ρ) t
        (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
      ≤ 2 * t * L ^ 2 * ∑ ρ : Lift s N, Rr t ρ := by
  simp_rw [wsum_hits]
  rw [← mul_sum, sum_lift_wsum, sum_Rr]
  simp only [mul_sum univ]
  refine sum_le_sum fun u _ => sum_le_sum fun w _ => sum_le_sum fun F _ => ?_
  by_cases hP : Par F u w
  swap
  · simp only [ite_eq_right hP, mul_zero, le_refl]
  simp only [ite_eq_left hP]
  rw [← mul_sum univ]
  have h := hits_le L F w
  generalize ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then
        ((L - (#F + 1) : ℕ) : ℝ) * hits ρ F w else 0) = c at h ⊢
  calc (N : ℝ) * (t * (t ^ #F * c)) = t * t ^ #F * (N * c) := by ring
    _ ≤ t * t ^ #F * (2 * L ^ 2 * tot F) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * t * L ^ 2 * (t ^ #F * tot F) := by ring

/-- The weight of the even sets with at most `L / 2` edges. -/
def small (t : ℝ) (L : ℕ) (ρ : Lift s N) : ℝ :=
  ∑ D ∈ (liftGraph ρ).edgeFinset.powerset, if Evn D ∧ 2 * #D ≤ L then t ^ #D else 0

/-- The closed worms with an isolated end. -/
lemma small_le_wsum {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 2 * L ≤ s * N) (ρ : Lift s N) :
    (L * (s * N) / 4 : ℝ) * small t L ρ
      ≤ wsum (liftGraph ρ) t (fun F v => if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0) := by
  have h1 : ∑ u, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset,
        (if Evn F then t ^ #F * (if deg F u = 0 then ((L - #F : ℕ) : ℝ) else 0) else 0)
      ≤ wsum (liftGraph ρ) t (fun F v => if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0) := by
    unfold wsum
    refine sum_le_sum fun u _ => ?_
    simp_rw [← par_self u]
    refine single_le_sum (f := fun v => ∑ F ∈ (liftGraph ρ).edgeFinset.powerset, if Par F u v then
      t ^ #F * (if deg F v = 0 then ((L - #F : ℕ) : ℝ) else 0) else 0) (fun v _ => ?_) (mem_univ u)
    exact sum_nonneg fun F _ => by split_ifs <;> positivity
  refine le_trans ?_ h1
  rw [sum_comm, small, mul_sum]
  refine sum_le_sum fun D _ => ?_
  by_cases hD : Evn D ∧ 2 * #D ≤ L
  · simp only [hD.1, hD.2, true_and, ite_true]
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : s * N ≤ 2 * #{v : Fin s × Fin N | deg D v = 0} := by
      have h3 := card_support_le D
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin s × Fin N))) (fun z => 1 ≤ deg D z)
      have h5 : ({v | ¬ 1 ≤ deg D v} : Finset (Fin s × Fin N)) = ({v | deg D v = 0} : Finset _) := by
        ext v; simp
      rw [h5, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h4
      omega
    have h6 : L ≤ 2 * (L - #D) := by omega
    have h2' : (s * N : ℝ) ≤ 2 * #{v : Fin s × Fin N | deg D v = 0} := by exact_mod_cast h2
    have h6' : (L : ℝ) ≤ 2 * ((L - #D : ℕ) : ℝ) := by exact_mod_cast h6
    calc (L * (s * N) / 4 : ℝ)
        ≤ (2 * ((L - #D : ℕ) : ℝ)) * (2 * #{v : Fin s × Fin N | deg D v = 0}) / 4 := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right hD, mul_zero]
    exact sum_nonneg fun u _ => by split_ifs <;> positivity

/-- **Small even sets** are outweighed by the two-point sums. -/
theorem small_le {Δ : ℕ} (hs : s = baseSize Δ) (hN : 0 < N) {t : ℝ} (ht : 0 < t) (htΔ : t * Δ = 1 + t) {L : ℕ}
    (hL : 2 * L ≤ s * N) (hLt : t * L ^ 2 ≤ N) :
    (L * (s * N) / 4 : ℝ) * ∑ ρ : Lift s N, small t L ρ ≤ 3 * ∑ ρ : Lift s N, Rr t ρ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : 0 ≤ ∑ ρ : Lift s N, Rr t ρ := by
    refine sum_nonneg fun ρ _ => ?_
    rw [Rr_eq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  have h1 : (L * (s * N) / 4 : ℝ) * ∑ ρ : Lift s N, small t L ρ
      ≤ ∑ ρ : Lift s N, wsum (liftGraph ρ) t
          (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v) + ∑ ρ : Lift s N, Rr t ρ := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ρ _ => ?_
    refine (small_le_wsum ht.le hL ρ).trans ((worm_ineq (Δ := Δ) ?_ ht htΔ L).trans ?_)
    · intro v
      exact liftGraph_degree hs ρ v
    · refine add_le_add le_rfl (wsum_le_wsum ht.le fun F _ v => ?_)
      split_ifs <;> norm_num
  have h2 := hit_le (s := s) (N := N) ht.le L
  have h3 : N * ∑ ρ : Lift s N, wsum (liftGraph ρ) t
        (fun F v => (if 2 ≤ deg F v then ((L - #F : ℕ) : ℝ) else 0) * deg F v)
      ≤ N * (2 * ∑ ρ : Lift s N, Rr t ρ) := by
    refine h2.trans ?_
    calc 2 * t * L ^ 2 * ∑ ρ : Lift s N, Rr t ρ = 2 * (t * L ^ 2) * ∑ ρ : Lift s N, Rr t ρ := by ring
      _ ≤ 2 * N * ∑ ρ : Lift s N, Rr t ρ := by gcongr
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_left h3 hN'
  linarith

lemma sum_deg (D : Finset (Sym2 (Fin s × Fin N))) (hD : ∀ e ∈ D, ¬ e.IsDiag) : ∑ v, deg D v = 2 * #D := by
  simp only [deg, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  have := hD e he
  induction e with
  | _ a b =>
    have hab : a ≠ b := by simpa using this
    rw [← card_filter, ← card_pair hab]
    congr 1
    ext z
    simp

/-- **Closing**: the expected number of edges of an even set, away from nearly full matchings. -/
theorem large_le {t : ℝ} (ht : 0 ≤ t) :
    N * ∑ ρ : Lift s N, ∑ D ∈ (liftGraph ρ).edgeFinset.powerset,
        (if Evn D ∧ (∀ x y, x ≠ y → Good D s(x, y)) then t ^ #D * (2 * #D) else 0)
      ≤ 10 * t * ∑ ρ : Lift s N, Rr t ρ := by
  let φ : Finset (Sym2 (Fin s × Fin N)) → Fin s × Fin N → Fin s × Fin N → ℝ := fun D v w =>
    if Evn D ∧ Good D s(v.1, w.1) then t ^ #D else 0
  have h1 : ∀ ρ : Lift s N, ∑ D ∈ (liftGraph ρ).edgeFinset.powerset,
        (if Evn D ∧ (∀ x y, x ≠ y → Good D s(x, y)) then t ^ #D * (2 * #D) else 0)
      ≤ ∑ v, ∑ w, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset,
          if (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F then φ (insert s(v, w) F) v w else 0 := by
    intro ρ
    rw [← sum_delete (liftGraph ρ) φ]
    have : ∀ v, ∑ w, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset,
          (if (liftGraph ρ).Adj v w ∧ s(v, w) ∈ F then φ F v w else 0)
        = ∑ F ∈ (liftGraph ρ).edgeFinset.powerset, ∑ w,
          (if (liftGraph ρ).Adj v w ∧ s(v, w) ∈ F then φ F v w else 0) := fun v => sum_comm
    simp_rw [this]
    rw [sum_comm]
    refine sum_le_sum fun D hD => ?_
    have hD' := mem_powerset.1 hD
    split_ifs with h
    · rw [show (2 * #D : ℝ) = ((∑ v, deg D v : ℕ) : ℝ) by
        rw [sum_deg D (not_isDiag_of_subset _ hD')]; push_cast; ring]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [deg_eq_card, card_filter]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun w _ => ?_
      by_cases hvw : s(v, w) ∈ D
      · have hadj : (liftGraph ρ).Adj v w := by simpa using hD' hvw
        rw [ite_eq_left hvw, ite_eq_left ⟨hadj, hvw⟩, mul_one]
        simp only [φ]
        rw [ite_eq_left ⟨h.1, h.2 _ _ hadj.1.ne⟩]
      · rw [ite_eq_right hvw, ite_eq_right fun h => hvw h.2, mul_zero]
    · refine sum_nonneg fun v _ => sum_nonneg fun w _ => ?_
      simp only [φ]
      split_ifs <;> positivity
  have h2 : ∑ ρ : Lift s N, ∑ v, ∑ w, ∑ F ∈ (liftGraph ρ).edgeFinset.powerset,
        (if (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F then φ (insert s(v, w) F) v w else 0)
      = ∑ v, ∑ w, ∑ F, ∑ ρ : Lift s N, if F ⊆ (liftGraph ρ).edgeFinset then
        (if (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F then φ (insert s(v, w) F) v w else 0) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_lift_powerset _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ => h1 ρ) (Nat.cast_nonneg N)).trans ?_
  rw [h2, sum_Rr, mul_sum, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun F _ => ?_
  have hrhs : 0 ≤ 10 * t * (if Par F v w then t ^ #F * (tot F : ℝ) else 0) := by
    split_ifs <;> positivity
  by_cases hok : (v.1 ≠ w.1 ∧ s(v, w) ∉ F) ∧ Par F v w ∧ Good (insert s(v, w) F) s(v.1, w.1)
  · obtain ⟨⟨hvw, he⟩, hP, hg⟩ := hok
    have hne : v ≠ w := fun h => hvw (by rw [h])
    have hgood : N ≤ 10 * (N - #(cls F s(v.1, w.1))) := by
      have : #(cls (insert s(v, w) F) s(v.1, w.1)) = #(cls F s(v.1, w.1)) + 1 := by
        unfold cls
        rw [filter_insert, ite_eq_left (by simp), card_insert_of_notMem (by simp [he])]
      unfold Good at hg
      rw [this] at hg
      omega
    have h3 := count_close hvw he hgood
    have h3' : (N : ℝ) * #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj v w}
        ≤ 10 * tot F := by exact_mod_cast h3
    have h4 : ∑ ρ : Lift s N, (if F ⊆ (liftGraph ρ).edgeFinset then
          (if (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F then φ (insert s(v, w) F) v w else 0) else 0)
        ≤ t * t ^ #F * #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj v w} := by
      rw [card_filter]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun ρ _ => ?_
      by_cases h5 : F ⊆ (liftGraph ρ).edgeFinset
      · by_cases h6 : (liftGraph ρ).Adj v w
        · simp only [h5, h6, he, not_false_iff, and_self, ite_true, mul_one, φ, card_insert_of_notMem he]
          split_ifs
          · exact le_of_eq (pow_succ' _ _)
          · positivity
        · simp [h5, h6]
      · simp [h5]
    rw [ite_eq_left hP]
    calc _ ≤ (N : ℝ) * (t * t ^ #F *
          #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj v w}) := by gcongr
      _ = t * t ^ #F * (N * #{ρ : Lift s N | F ⊆ (liftGraph ρ).edgeFinset ∧ (liftGraph ρ).Adj v w}) := by ring
      _ ≤ t * t ^ #F * (10 * tot F) := by gcongr
      _ = _ := by ring
  · rw [sum_eq_zero, mul_zero]
    · exact hrhs
    · intro ρ _
      by_cases h5 : F ⊆ (liftGraph ρ).edgeFinset
      · by_cases h6 : (liftGraph ρ).Adj v w ∧ s(v, w) ∉ F
        · rw [ite_eq_left h5, ite_eq_left h6]
          simp only [φ]
          refine ite_eq_right fun h7 => hok ⟨⟨h6.1.1.ne, h6.2⟩, ?_, h7.2⟩
          exact (par_insert h6.1.ne h6.2).1 ((par_self v).2 h7.1)
        · rw [ite_eq_left h5, ite_eq_right h6]
      · rw [ite_eq_right h5]

/-- The weight of the good even sets, counted with twice their number of edges. -/
def goodSum (t : ℝ) (ρ : Lift s N) : ℝ := ∑ D ∈ (liftGraph ρ).edgeFinset.powerset,
  if Evn D ∧ (∀ x y, x ≠ y → Good D s(x, y)) then t ^ #D * (2 * #D) else 0

lemma Rr_nonneg {t : ℝ} (ht : 0 ≤ t) (ρ : Lift s N) : 0 ≤ Rr t ρ := by
  rw [Rr_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Every even set is small, or large and good, or bad. -/
lemma split_even [Nonempty (Fin s × Fin N)] {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hst : s * t ≤ 3) (L : ℕ)
    (ρ : Lift s N) : L * Zr t ρ ≤ L * small t L ρ + goodSum t ρ + L * (9 * Zr t ρ / 16) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_le ht ht1 hst ρ) hL))
  rw [Zr, small, goodSum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have hp : 0 ≤ t ^ #D := by positivity
  have hsnn : 0 ≤ (L : ℝ) * (if Evn D ∧ 2 * #D ≤ L then t ^ #D else 0) := by split_ifs <;> positivity
  by_cases he : Evn D
  swap
  · simp only [he, false_and, ite_false, mul_zero, add_zero, le_refl]
  simp only [he, true_and, ite_true] at hsnn ⊢
  by_cases hg : ∀ x y, x ≠ y → Good D s(x, y)
  · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    by_cases hsm : 2 * #D ≤ L
    · rw [ite_eq_left hsm]
      have : 0 ≤ t ^ #D * (2 * #D) := by positivity
      linarith
    · rw [ite_eq_right hsm]
      have h1 : (L : ℝ) ≤ 2 * #D := by exact_mod_cast (not_le.1 hsm).le
      have := mul_le_mul_of_nonneg_left h1 hp
      linarith
  · rw [ite_eq_right hg, ite_eq_left hg]
    linarith

lemma final_arith {L m Z S B R : ℝ} (hm : 0 ≤ m) (_hR : 0 ≤ R) (h1 : L * m / 4 * S ≤ 3 * R)
    (h2 : m * B ≤ 30 * R) (h3 : L * Z ≤ L * S + B + L * (9 * Z / 16)) : L * m / 96 * Z ≤ R := by
  have h4 := mul_le_mul_of_nonneg_left h3 hm
  have e1 : m * (L * S + B + L * (9 * Z / 16)) = 4 * (L * m / 4 * S) + m * B + 9 * m * (L * Z) / 16 := by ring
  have e2 : L * m / 96 * Z = m * (L * Z) / 96 := by ring
  rw [e1] at h4
  rw [e2]
  linarith

/-- **A lift with a large second moment.** -/
theorem exists_lift {Δ : ℕ} (hs : s = baseSize Δ) (hN : 0 < N) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (htΔ : t * Δ = 1 + t) {L : ℕ} (hL : 2 * L ≤ s * N) (hLt : t * L ^ 2 ≤ N) :
    ∃ ρ : Lift s N, (L * (s * N) / 96 : ℝ) * Zr t ρ ≤ Rr t ρ := by
  have hp : 0 < Δ := Nat.pos_of_ne_zero fun h => by rw [h] at htΔ; simp only [Nat.cast_zero, mul_zero] at htΔ; linarith
  have hb := baseSize_cases Δ
  have : Nonempty (Fin s × Fin N) := ⟨(⟨0, by omega⟩, ⟨0, hN⟩)⟩
  have hst : (s : ℝ) * t ≤ 3 := by
    rcases hb with hb | hb <;> rw [hs, hb] <;> push_cast <;> linarith
  have h1 := small_le hs hN ht htΔ hL hLt
  have h2 : N * ∑ ρ : Lift s N, goodSum t ρ ≤ 10 * t * ∑ ρ : Lift s N, Rr t ρ := large_le ht.le
  have hR0 : 0 ≤ ∑ ρ : Lift s N, Rr t ρ := sum_nonneg fun ρ _ => Rr_nonneg ht.le ρ
  have h3 : L * ∑ ρ : Lift s N, Zr t ρ ≤ L * ∑ ρ : Lift s N, small t L ρ + ∑ ρ : Lift s N, goodSum t ρ
      + L * (∑ ρ : Lift s N, 9 * Zr t ρ / 16) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun ρ _ => split_even ht.le ht1 hst L ρ
  rw [← sum_div, ← mul_sum] at h3
  have h4 : (s * N : ℝ) * ∑ ρ : Lift s N, goodSum t ρ ≤ 30 * ∑ ρ : Lift s N, Rr t ρ := by
    generalize ∑ ρ : Lift s N, goodSum t ρ = B at h2 ⊢
    generalize ∑ ρ : Lift s N, Rr t ρ = R at h2 hR0 ⊢
    calc (s * N : ℝ) * B = s * (N * B) := by ring
      _ ≤ s * (10 * t * R) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)
      _ = (s * t) * (10 * R) := by ring
      _ ≤ 3 * (10 * R) := mul_le_mul_of_nonneg_right hst (by positivity)
      _ = 30 * R := by ring
  have h5 := final_arith (by positivity) hR0 h1 h4 h3
  rw [mul_sum] at h5
  obtain ⟨ρ, -, hρ⟩ := exists_le_of_sum_le univ_nonempty h5
  exact ⟨ρ, hρ⟩

end CriticalMixing.IsingLower
