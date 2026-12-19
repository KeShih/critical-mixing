import CriticalMixing.Entropy.Discount

/-!
# Summing the derivative mass

Choose the positive log-activity shift small enough that the one-block
survival estimate still yields contraction. The order law stays uniform.
-/

noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d m : ℕ} {ℓ : V → ℝ} {r : ℝ} {Q : St V}

def BlockBound (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (m : ℕ) : Prop :=
  ∀ Q : St V, Nontop G Q → (uw G d unifOrd ℓ)^[m] (fun _ => 1) Q ≤ 3/4

lemma exp_at_block (hr : 0 ≤ r) (h : r * m ≤ 1/16) {j : ℕ} (hj : j ≤ m) :
    Real.exp r ^ j ≤ 16/15 := by
  have h1 : (j : ℝ) * r ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hr).trans (by rwa [mul_comm])
  rw [← Real.exp_natCast_mul]
  let x := (j : ℝ) * r
  have h2 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)] at h2
  change Real.exp x ≤ _
  change x ≤ _ at h1
  nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le]

lemma near_Z_sum (hS : Sys G d ℓ (Real.exp r)) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hB : BlockBound G d ℓ m) (hr : r * m ≤ 1/16)
    (hQ : Nontop G Q) (n : ℕ) :
    ∑ j ∈ range n, Z G unifOrd ℓ j Q ≤ 20 * m := by
  have hΩ : IsOrd (unifOrd (V := V)) := High.unifOrd_isOrd
  have hZ := Z_sq_scaled hS (Real.one_le_exp h0) (Real.exp_le_exp.mpr h1) hΩ
  have hcut : ∀ R, Nontop G R → Z G unifOrd ℓ m R ≤ 9/10 := by
    intro R hR
    have h2 := (hZ m R hR).trans (mul_le_mul_of_nonneg_left (hB R hR) (by positivity))
    nlinarith [exp_at_block h0 hr (le_refl m)]
  have hshort : ∑ j ∈ range m, Z G unifOrd ℓ j Q ≤ 2 * m := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun j hj => ?_).trans (le_of_eq ?_)
    · have hw := High.uw_one_le (ℓ := ℓ) (le_trans (by norm_num) hS.two_le) hS.degree_le hQ j
      have h2 := (hZ j Q hQ).trans (mul_le_of_le_one_right (by positivity) hw)
      nlinarith [exp_at_block h0 hr (mem_range.mp hj).le]
    · rw [card_range, nsmul_eq_mul, mul_comm]
  have htail : ∀ j, Z G unifOrd ℓ (m+j) Q ≤ 9/10 * Z G unifOrd ℓ j Q := by
    intro j
    rw [Nat.add_comm, Z, Zg_add, ← Zg_smul]
    exact Zg_mono hΩ (fun R hR _ => by simpa only [Z, mul_one] using hcut R hR) j Q hQ
  have hfull : ∑ j ∈ range n, Z G unifOrd ℓ j Q ≤ ∑ j ∈ range (m+n), Z G unifOrd ℓ j Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun j _ _ => Z_nonneg hΩ j Q
  rw [Finset.sum_range_add] at hfull
  have ht := Finset.sum_le_sum (s := range n) (fun j _ => htail j)
  rw [← Finset.mul_sum] at ht
  linarith

lemma near_xQ_le (hS : Sys G d ℓ (Real.exp r)) (h1 : r ≤ 1) (Q : St V) :
    xQ G d ℓ Q ≤ 8 := by
  have hd := hS.two_le
  have h2 : (d : ℝ) * pr G ℓ Q ≤ Real.exp 1 * 16 := by
    calc _ ≤ (d : ℝ) * (Real.exp r * lamC d) :=
            mul_le_mul_of_nonneg_left ((pr_le_lam weitzRecursion hS.nonneg Q).trans (hS.le _))
              (Nat.cast_nonneg _)
      _ = Real.exp r * (d * lamC d) := by ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr h1) (d_mul_lamC_le hd)
        (mul_nonneg (Nat.cast_nonneg d) (lamC_pos hd).le) (Real.exp_pos _).le
  rw [xQ, Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith [Real.exp_one_lt_d9]⟩

lemma near_xPhi (hS : Sys G d ℓ (Real.exp r)) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hB : BlockBound G d ℓ m) (hr : r * m ≤ 1/16)
    (hQ : Nontop G Q) (n : ℕ) :
    xQ G d ℓ Q * Phi G unifOrd ℓ n Q ≤ 160 * m := by
  rw [xQ_mul_Phi hS.nonneg]
  calc ∑ j ∈ range n, Zg G unifOrd ℓ (xQ G d ℓ) j Q
      ≤ ∑ j ∈ range n, 8 * Z G unifOrd ℓ j Q := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Z, ← Zg_smul]
        exact Zg_mono High.unifOrd_isOrd (fun R _ _ => by simpa using near_xQ_le hS h1 R) j Q hQ
    _ = 8 * ∑ j ∈ range n, Z G unifOrd ℓ j Q := by rw [Finset.mul_sum]
    _ ≤ 160 * m := by linarith [near_Z_sum hS h0 h1 hB hr hQ n]

lemma near_Phi_le (hS : Sys G d ℓ (Real.exp r)) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hB : BlockBound G d ℓ m) (hr : r * m ≤ 1/16) (hm : 1 ≤ m) (Q : St V) (k : ℕ) :
    Phi G unifOrd ℓ k Q ≤ 2000 * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hΩ : IsOrd (unifOrd (V := V)) := High.unifOrd_isOrd
  cases k with
  | zero => rw [Phi]; positivity
  | succ k =>
    by_cases hl : Live ℓ Q
    swap
    · rw [Phi, ite_eq_right hl]; positivity
    rw [Phi_succ_slots k hl]
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast hS.two_le
    have h2 : ∀ ρ, ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) * Phi G unifOrd ℓ k (child G ρ Q u) ≤
        1920 * m := by
      intro ρ
      have h3 : ∀ u ∈ slots G Q, pr G ℓ (child G ρ Q u) * Phi G unifOrd ℓ k (child G ρ Q u) ≤
          1280 * m / d := by
        intro u hu
        have hu' : Nontop G (child G ρ Q u) := child_nontop (Finset.mem_filter.1 hu).1
        rw [le_div_iff₀ (by linarith)]
        have h4 := near_xPhi hS h0 h1 hB hr hu' k
        have h5 := near_xQ_le hS h1 (child G ρ Q u)
        calc _ = xQ G d ℓ (child G ρ Q u) *
              (xQ G d ℓ (child G ρ Q u) * Phi G unifOrd ℓ k (child G ρ Q u)) := by
              rw [← mul_assoc, ← sq, xQ_sq hS.nonneg]; ring
          _ ≤ 8 * (160 * m) := mul_le_mul h5 h4
              (mul_nonneg (xQ_nonneg _) (Phi_nonneg hS.nonneg hΩ _ _)) (by norm_num)
          _ = _ := by ring
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h6 : ((slots G Q).card : ℝ) ≤ d + 1 := by exact_mod_cast card_slots_le hS.degree_le Q
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      have h7 : ((slots G Q).card : ℝ) * 1280 ≤ 1920 * d := by linarith
      linarith [mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
    linarith [ord_sum_le hΩ Q.2 h2]

/-- Critical-volume bound in a log-activity window of constant times the reciprocal
of the square root of the effective volume. -/
theorem nearInfluence :
    ∃ b C : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
      (ℓ : V → ℝ) (r : ℝ), 0 < r → r ≤ b / √(NN V d) → Sys G d ℓ (Real.exp r) →
        ∀ Q k, Phi G unifOrd ℓ k Q ≤ C / r := by
  obtain ⟨M, hM, hb⟩ := High.exists_short_block
  have hM' : 0 < M := by linarith
  refine ⟨1/(16*M), 125, by positivity, (div_le_one (by positivity)).mpr (by linarith),
    by norm_num, ?_⟩
  intro V _ _ G d ℓ r hr hsmall hS Q k
  obtain ⟨m, hm, hle, h⟩ := hb V d hS.two_le
  have hN : 1 ≤ NN V d := by unfold NN; exact le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ √(NN V d) := Real.one_le_sqrt.mpr hN
  have hrm : r * m ≤ 1 / 16 := by
    refine (mul_le_mul hsmall hle (Nat.cast_nonneg m) (by positivity)).trans ?_
    have hpos : 0 < √(NN V d) := by linarith
    field_simp
    norm_num
  have hr1 : r ≤ 1 := by
    have hmx : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  refine (near_Phi_le hS hr.le hr1 (h G hS.degree_le ℓ) hrm hm Q k).trans ?_
  rw [le_div_iff₀ hr]
  linarith

end CriticalMixing.HardCoreUpper
