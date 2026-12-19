import CriticalMixing.HardCore.Upper.High.Score

/-!
# Survival of an ordered deletion walk

Simple paths with a chord survive the order test with probability at most
one half. For an induced path of length twice k, average the prefix bound
over lengths k+1 through 2k and use the induced endpoint moment.
-/

noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.HardCoreUpper.High
open Shared (simplePaths IsInduced)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d k : ℕ} {ℓ : V → ℝ} {Q : St V}

def inducedMass (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (Q : St V) (j : ℕ) :=
  av d j fun l => if IL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0

lemma inducedMass_anti (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (hQ : Nontop G Q) : Antitone (inducedMass G d ℓ Q) := by
  intro j m hjm
  exact av_take_le hd hG (IL G ℓ Q.1 Q.2) (fun _ h => h.1)
    (fun _ _ h => (IL_snoc.mp h).1) hjm (.inr hQ) (fun _ => 1) (fun _ => zero_le_one)

lemma inducedMass_succ (j : ℕ) :
    inducedMass G d ℓ Q (j + 1) ≤
      (∑ z, (((simplePaths G Q.2 z (j + 1)).filter (IsInduced G)).card : ℝ) / (d : ℝ)^j) / d := by
  rw [inducedMass, av_snoc]
  simp only [av, ← Finset.sum_div, div_right_comm _ (d : ℝ) ((d : ℝ)^j)]
  rw [Finset.sum_comm]
  exact div_le_div_of_nonneg_right (by
    rw [Finset.sum_div]
    conv_rhs => rw [Finset.sum_div]
    exact Finset.sum_le_sum fun z _ => av_ind_end_le (G := G) (ℓ := ℓ) (A := Q.1) (x := Q.2) (d := d) z j) (Nat.cast_nonneg d)

lemma inducedMass_two {C : ℝ} (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (hQ : Nontop G Q) (hk : 1 ≤ k)
    (ht : ∀ z, ∑ j ∈ Ico k (2*k),
      (((simplePaths G Q.2 z (j + 1)).filter (IsInduced G)).card : ℝ) / (d : ℝ)^j ≤ C / k)
    (hscale : 4 * (Fintype.card V / (d : ℝ)) * C ≤ (k : ℝ)^2) :
    inducedMass G d ℓ Q (2*k) ≤ 1/4 := by
  let f := inducedMass G d ℓ Q
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : (k : ℝ) * f (2*k) ≤ Fintype.card V / (d : ℝ) * (C / k) := by
    calc (k : ℝ) * f (2*k)
        = ∑ _j ∈ Ico k (2*k), f (2*k) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*k-k=k by omega]
      _ ≤ ∑ j ∈ Ico k (2*k), f (j+1) :=
          Finset.sum_le_sum fun j hj => inducedMass_anti hd hG hQ (mem_Ico.mp hj).2
      _ ≤ ∑ j ∈ Ico k (2*k), (∑ z,
          (((simplePaths G Q.2 z (j+1)).filter (IsInduced G)).card : ℝ) / (d : ℝ)^j) / d :=
          Finset.sum_le_sum fun j _ => inducedMass_succ j
      _ ≤ (∑ _z : V, C / (k : ℝ)) / d := by
          rw [← Finset.sum_div, Finset.sum_comm]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ht z) hd'.le
      _ = Fintype.card V / (d : ℝ) * (C / k) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
  change f (2*k) ≤ _
  refine le_of_mul_le_mul_left (h.trans ?_) hk'
  rw [← mul_div_assoc, div_le_iff₀ hk']
  linarith

lemma survive_half (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1)
    (hQ : Nontop G Q) (j : ℕ) :
    (uw G d unifOrd ℓ)^[j] (fun _ => 1) Q ≤ (1 + inducedMass G d ℓ Q j) / 2 := by
  have h5 := uw_le_av_SL (G := G) (ℓ := ℓ) (d := d) (g := fun _ => 1)
    (fun _ => zero_le_one) j Q
  have h6 := av_SL_le_one (ℓ := ℓ) hd hG j hQ
  have h7 : av d j (fun l => if SL G ℓ Q.1 Q.2 l then kap G (Q.2 :: l) * 1 else 0) =
      1 / 2 * (av d j (fun l => if SL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0) +
        av d j fun l => if IL G ℓ Q.1 Q.2 l then (1 : ℝ) else 0) := by
    rw [← av_add, ← av_mul_left]
    refine av_congr fun l _ => ?_
    by_cases hs : SL G ℓ Q.1 Q.2 l <;> by_cases hi : Shared.IsInduced G (Q.2 :: l) <;>
      simp only [hs, hi, IL, kap, and_true, and_false, ite_true, ite_false] <;> norm_num
  rw [h7] at h5
  unfold inducedMass
  linarith

/-- The length depends only on the graph order and degree cap. -/
theorem exists_short_block :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (d : ℕ), 2 ≤ d →
      ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ M * √(NN V d) ∧
      ∀ G : SimpleGraph V, (∀ v, G.degree v ≤ d + 1) → ∀ (ℓ : V → ℝ) (Q : St V),
        Nontop G Q → (uw G d unifOrd ℓ)^[m] (fun _ => 1) Q ≤ 3/4 := by
  obtain ⟨C, hC, ht⟩ := exists_indTail
  refine ⟨2 * (C+2), by linarith, ?_⟩
  intro V _ _ d hd
  have hN : 1 ≤ NN V d := by unfold NN; exact le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ √(NN V d) := Real.one_le_sqrt.mpr hN
  let k := ⌈(C+1) * √(NN V d)⌉₊
  have hk : (C+1) * √(NN V d) ≤ (k : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := le_trans (by nlinarith) hk
    exact_mod_cast this
  refine ⟨2*k, by omega, ?_, ?_⟩
  · have hu : (k : ℝ) < (C+1) * √(NN V d) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  intro G hG ℓ Q hQ
  have hscale : 4 * (Fintype.card V / (d : ℝ)) * C ≤ (k : ℝ)^2 := by
    calc
      _ ≤ (C+1)^2 * NN V d := by
        have h0 : 0 ≤ NN V d := by linarith
        have he : Fintype.card V / (d : ℝ) = NN V d - 1 := by unfold NN; ring
        rw [he]
        nlinarith [mul_nonneg (sq_nonneg (C - 1)) h0]
      _ = ((C+1) * √(NN V d))^2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
      _ ≤ _ := by gcongr
  have hi := inducedMass_two (ℓ := ℓ) (by omega : 1 ≤ d) hG hQ h1
    (fun z => ht V G d hd hG Q.2 z k (2*k) h1) hscale
  exact (survive_half (ℓ := ℓ) (by omega) hG hQ (2*k)).trans (by linarith)

end CriticalMixing.HardCoreUpper.High
