import CriticalMixing.HardCore.Upper.High.Score

/-!
# The test family of Section 9

The tests of a query are indexed by the lists of length `m`. The list `l` has the weight `d ^ (-m)` if the query is
nontop and `l` is a good path for the record, and its coefficient vector is `1 / m` on `U ∩ F`.

* `static_col_le`: the static walks of a given length that end at a vertex have total weight at most `2`.
* `testFamily`: the bounds of Proposition 7.1(iii).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Shared (simplePaths)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {t : ℝ}

/-! ## The index set -/

/-- The list with index `k`. -/
def ix (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (k : Fin (Ls V m).card) : List V :=
  ((Ls V m).equivFin.symm k).1

theorem ix_length (m : ℕ) (k : Fin (Ls V m).card) : (ix V m k).length = m :=
  mem_Ls.1 ((Ls V m).equivFin.symm k).2

theorem sum_ix (m : ℕ) (F : List V → ℝ) : ∑ k, F (ix V m k) = ∑ l ∈ Ls V m, F l := by
  rw [← Finset.sum_coe_sort (Ls V m) F]
  exact Fintype.sum_equiv (Ls V m).equivFin.symm _ _ fun k => rfl

/-- The weight of a test. -/
def rhoT (G : SimpleGraph V) (d : ℕ) (t : ℝ) (ℓ : V → ℝ) (Q : St V) (k : Fin (Ls V (mB t)).card) : ℝ :=
  if Nontop G Q ∧ GoodP G t ℓ Q (ix V (mB t) k) then ((d : ℝ) ^ mB t)⁻¹ else 0

/-- The coefficients of a test. -/
def cT (G : SimpleGraph V) (t : ℝ) (ℓ : V → ℝ) (Q : St V) (k : Fin (Ls V (mB t)).card) (z : V) : ℝ :=
  if z ∈ nbr G (jB t) (mB t) Q.2 (ix V (mB t) k) ∧ ℓ z ≠ 0 then (mB t : ℝ)⁻¹ else 0

/-- Sums over the tests are averages over the good paths. -/
theorem sum_rhoT (Q : St V) (F : List V → ℝ) : ∑ k, rhoT G d t ℓ Q k * F (ix V (mB t) k) =
    av d (mB t) fun l => if Nontop G Q ∧ GoodP G t ℓ Q l then F l else 0 := by
  rw [av, div_eq_inv_mul, Finset.mul_sum, ← sum_ix]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold rhoT
  split_ifs <;> simp

/-! ## Columns of the static walk -/

/-- The static walks of length `n` that end at `y` have total weight at most `2`. -/
theorem static_col_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) (y : V) :
    ∑ i, (sw G d unifOrd)^[n] (fun Q => if Q.2 = y then 1 else 0) (∅, i) ≤ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ∀ i, (sw G d unifOrd)^[n] (fun Q => if Q.2 = y then 1 else 0) (∅, i) ≤
      ((simplePaths G y i n).card : ℝ) / (d : ℝ) ^ n := fun i => by
    rw [← Shared.card_simplePaths_comm G i y n]
    refine (uw_le_av_SL (g := fun v => if v = y then 1 else 0)
      (fun v => by split_ifs <;> norm_num) n (∅, i)).trans
      (le_trans (av_mono fun l _ => ?_) (av_end_le (ℓ := fun _ => 1) (A := ∅) y n))
    split_ifs
    · rw [mul_one]; exact kap_le_one _
    · rw [mul_zero]
    · exact le_rfl
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, div_one]
    exact (Shared.sum_pathWeight_zero_le G y).trans (by norm_num)
  · refine (Shared.sum_pathWeight_level_le hd hG y hn).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith

/-- The mass that the tests of a query put on `z`, in terms of the static walk. -/
theorem sum_test_le (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj : 1 ≤ jB t) (z : V) (Q : St V) :
    ∑ k, rhoT G d t ℓ Q k * cT G t ℓ Q k z ≤
      (mB t : ℝ)⁻¹ * ∑ j ∈ Ico (jB t) (mB t), ∑ y ∈ G.neighborFinset z,
        (sw G d unifOrd)^[j] (fun Q' => if Q'.2 = y then 1 else 0) Q := by
  set m := mB t
  set F : ℕ → V → List V → ℝ := fun j y l => if en Q.2 (l.take j) = y then 1 else 0 with hF
  have hF0 : ∀ j y l, 0 ≤ F j y l := fun j y l => by simp only [hF]; split_ifs <;> norm_num
  have hm0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have e1 : ∑ k, rhoT G d t ℓ Q k * cT G t ℓ Q k z = av d m fun l =>
      if Nontop G Q ∧ GoodP G t ℓ Q l then
        (if z ∈ nbr G (jB t) m Q.2 l ∧ ℓ z ≠ 0 then (m : ℝ)⁻¹ else 0) else 0 := by
    rw [← sum_rhoT]; rfl
  rw [e1]
  calc _ ≤ av d m (fun l => (m : ℝ)⁻¹ * ∑ j ∈ Ico (jB t) m, ∑ y ∈ G.neighborFinset z,
        if IL G (fun _ => 1) Q.1 Q.2 l then F j y l else 0) := by
        refine av_mono fun l _ => ?_
        have hnn : ∀ j ∈ Ico (jB t) m, 0 ≤ ∑ y ∈ G.neighborFinset z,
            if IL G (fun _ => 1) Q.1 Q.2 l then F j y l else 0 := fun j _ =>
          Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hF0 j y l; exact le_rfl]
        have hR := mul_nonneg hm0 (Finset.sum_nonneg hnn)
        by_cases h1 : Nontop G Q ∧ GoodP G t ℓ Q l
        swap
        · rw [ite_eq_right h1]; exact hR
        by_cases h2 : z ∈ nbr G (jB t) m Q.2 l ∧ ℓ z ≠ 0
        swap
        · rw [ite_eq_left h1, ite_eq_right h2]; exact hR
        · rw [ite_eq_left h1, ite_eq_left h2]
          obtain ⟨-, ⟨j, hj, hadj⟩, -⟩ := mem_nbr.1 h2.1
          refine le_mul_of_one_le_right hm0 (le_trans ?_ (Finset.single_le_sum hnn hj))
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun y => if IL G (fun _ => 1) Q.1 Q.2 l then F j y l else 0)
            (fun y _ => by split_ifs <;> [exact hF0 j y l; exact le_rfl])
            ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm))
          simp only [hF, ite_eq_left (IL_one h1.2.1), ite_true]
          exact le_rfl
    _ = (m : ℝ)⁻¹ * ∑ j ∈ Ico (jB t) m, ∑ y ∈ G.neighborFinset z,
        av d m (fun l => if IL G (fun _ => 1) Q.1 Q.2 l then F j y l else 0) := by
        rw [av_mul_left, av_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => av_sum _ _ _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj' => Finset.sum_le_sum fun y _ => ?_)
          hm0
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj'
        refine (av_take_le hd hG _ (fun _ h => h.1) IL_of_snoc h2.le (Or.inl (hj.trans h1))
          (fun l => if en Q.2 l = y then (1 : ℝ) else 0) fun l => by split_ifs <;> norm_num).trans ?_
        exact av_IL_le_uw (ℓ := fun _ => 1) unifOrd_isOrd (g := fun v => if v = y then 1 else 0)
          (fun v => by split_ifs <;> norm_num) j Q

theorem sw_iter_mul_sum (n : ℕ) (c : ℝ) (s : Finset ℕ) (u : Finset V) (Q : St V) (f : V → St V → ℝ) :
    (sw G d unifOrd)^[n] (fun Q' => c * ∑ j ∈ s, ∑ y ∈ u, (sw G d unifOrd)^[j] (f y) Q') Q =
      c * ∑ j ∈ s, ∑ y ∈ u, (sw G d unifOrd)^[n + j] (f y) Q := by
  unfold sw
  rw [uw_iter_mul_left]
  simp only
  rw [uw_iter_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [uw_iter_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Function.iterate_add_apply]

/-- **Proposition 7.1(iii).** -/
theorem testFamily (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj : 1 ≤ jB t) (hm : 1 ≤ mB t)
    (hmt : (mB t : ℝ)⁻¹ ≤ √t) (hlJ : (lB t : ℝ) * JB t ≤ 20 * (del t)⁻¹ ^ 1004) :
    TestFamily G d unifOrd t ℓ 80 1004 (rhoT G d t ℓ) (cT G t ℓ) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < mB t := by exact_mod_cast hm
  refine ⟨fun Q k => ?_, fun Q => ?_, fun Q k z => ?_, fun Q k z hz => ?_, fun Q k z => ?_,
    fun Q k => ?_, fun z => ?_⟩
  · unfold rhoT; split_ifs <;> positivity
  · have h1 := sum_rhoT (G := G) (d := d) (t := t) (ℓ := ℓ) Q fun _ => 1
    simp only [mul_one] at h1
    rw [h1]
    by_cases hQ : Nontop G Q
    · refine le_trans (av_mono fun l _ => ?_) (av_SL_le_one (ℓ := ℓ) hd1 hG (mB t) hQ)
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exact absurd h2.2.1.1 h3
      · exact zero_le_one
      · exact le_rfl
    · rw [av_congr (F' := fun _ => 0) fun l _ => ite_eq_right fun h => hQ h.1]
      simp [av]
  · unfold cT; split_ifs <;> positivity
  · exact ite_eq_right fun h => h.2 hz
  · unfold cT; split_ifs <;> [exact hmt; exact Real.sqrt_nonneg t]
  · have h1 : ∑ z, cT G t ℓ Q k z ≤
        (mB t : ℝ)⁻¹ * (nbr G (jB t) (mB t) Q.2 (ix V (mB t) k)).card := by
      unfold cT
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_))
        (by positivity)
      exact (Finset.mem_filter.1 hz).2.1
    have h2 : (nbr G (jB t) (mB t) Q.2 (ix V (mB t) k)).card ≤ mB t * (d + 1) := by
      refine (Finset.card_le_card (t := (Ico (jB t) (mB t)).biUnion fun j =>
        G.neighborFinset (en Q.2 ((ix V (mB t) k).take j))) fun z hz => ?_).trans ?_
      · obtain ⟨-, ⟨j, hj', hadj⟩, -⟩ := mem_nbr.1 hz
        exact Finset.mem_biUnion.2 ⟨j, hj', (SimpleGraph.mem_neighborFinset _ _ _).2 hadj⟩
      · refine (Finset.card_biUnion_le_card_mul _ _ (d + 1) fun j _ =>
          (G.card_neighborFinset_eq_degree _).le.trans (hG _)).trans ?_
        rw [Nat.card_Ico]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h3 : ((nbr G (jB t) (mB t) Q.2 (ix V (mB t) k)).card : ℝ) ≤ mB t * (d + 1) := by
      exact_mod_cast h2
    calc _ ≤ _ := h1
      _ ≤ (mB t : ℝ)⁻¹ * (mB t * (d + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = d + 1 := inv_mul_cancel_left₀ hm0.ne' _
      _ ≤ 80 * d := by linarith
  · set g : St V → ℝ := fun Q => ∑ k, rhoT G d t ℓ Q k * cT G t ℓ Q k z with hg
    have hlev : ∀ n, ∑ i, (sw G d unifOrd)^[n] g (∅, i) ≤ 4 * d := fun n => by
      have h1 : ∀ i, (sw G d unifOrd)^[n] g (∅, i) ≤ (mB t : ℝ)⁻¹ * ∑ j ∈ Ico (jB t) (mB t),
          ∑ y ∈ G.neighborFinset z,
            (sw G d unifOrd)^[n + j] (fun Q' => if Q'.2 = y then 1 else 0) (∅, i) := fun i => by
        rw [← sw_iter_mul_sum n _ _ _ _ fun y Q' => if Q'.2 = y then 1 else 0]
        exact uw_iter_mono unifOrd_isOrd (fun Q => sum_test_le hd1 hG hj z Q) n (∅, i)
      calc _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
        _ = (mB t : ℝ)⁻¹ * ∑ j ∈ Ico (jB t) (mB t), ∑ y ∈ G.neighborFinset z,
            ∑ i, (sw G d unifOrd)^[n + j] (fun Q' => if Q'.2 = y then 1 else 0) (∅, i) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ ≤ (mB t : ℝ)⁻¹ * ∑ _j ∈ Ico (jB t) (mB t), ∑ _y ∈ G.neighborFinset z, (2 : ℝ) := by
            gcongr with j _ y _
            exact static_col_le hd1 hG (n + j) y
        _ ≤ (mB t : ℝ)⁻¹ * (mB t * ((d + 1) * 2)) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ico,
              G.card_neighborFinset_eq_degree]
            have h2 : ((mB t - jB t : ℕ) : ℝ) ≤ mB t := by exact_mod_cast Nat.sub_le _ _
            have h3 : (G.degree z : ℝ) ≤ d + 1 := by exact_mod_cast hG z
            gcongr
        _ = (d + 1) * 2 := inv_mul_cancel_left₀ hm0.ne' _
        _ ≤ 4 * d := by linarith
    have h4 : ∑ i, prefSum G d unifOrd t g i ≤ lB t * JB t * (4 * d) := by
      unfold prefSum
      rw [Finset.sum_comm]
      calc _ = ∑ l ∈ Icc 1 (lB t), ∑ j ∈ range (JB t),
            ∑ i, (sw G d unifOrd)^[l + j * hB t] g (∅, i) :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ ≤ ∑ _l ∈ Icc 1 (lB t), ∑ _j ∈ range (JB t), (4 * d : ℝ) :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => hlev _
        _ = _ := by
            rw [Finset.sum_const, Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul,
              nsmul_eq_mul, Nat.add_sub_cancel, mul_assoc]
    calc _ ≤ lB t * JB t * (4 * d : ℝ) := h4
      _ ≤ 20 * (del t)⁻¹ ^ 1004 * (4 * d) := mul_le_mul_of_nonneg_right hlJ (by positivity)
      _ = 80 * d * (del t)⁻¹ ^ 1004 := by ring

end CriticalMixing.HardCoreUpper.High
