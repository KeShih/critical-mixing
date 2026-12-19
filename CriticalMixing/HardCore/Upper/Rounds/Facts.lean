import CriticalMixing.HardCore.Upper.Rounds.Posterior

/-!
# The reference law and the discrepancy at a record of positive probability

`postFacts` collects, for every record of positive probability, what Lemma 7.2 and Proposition 7.4 use:
the column sums of the covariance matrix, the size of the variances, and the split of the discrepancy
`z = small + big`. Here `big` is `z` on the sites where the probability grows by more than the factor
`B`. The split is an explicit function of the record.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The discrepancy on the sites whose probability grows by more than the factor `B`. -/
def big (B : ℝ) (ν μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) : ℝ :=
  if B * occ (post μ r Y) i < occ (post ν r Y) i then disc ν μ r Y i else 0

/-- The discrepancy on the other sites. -/
def small (B : ℝ) (ν μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) : ℝ :=
  if B * occ (post μ r Y) i < occ (post ν r Y) i then 0 else disc ν μ r Y i

theorem disc_split (B : ℝ) (ν μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) :
    disc ν μ r Y i = small B ν μ r Y i + big B ν μ r Y i := by
  unfold small big; split_ifs <;> simp

theorem occ_mem {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) : 0 ≤ occ p i ∧ occ p i ≤ 1 := by
  rw [occ_eq_sum]
  constructor
  · exact Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hp.nonneg σ; exact le_rfl]
  · rw [← hp.sum_eq_one]
    exact Finset.sum_le_sum fun σ _ => by split_ifs <;> [exact le_rfl; exact hp.nonneg σ]

theorem var1_nonneg {p : (V → Bool) → ℝ} (hp : IsLaw p) (i : V) : 0 ≤ var1 p i :=
  mul_nonneg (occ_mem hp i).1 (by linarith [(occ_mem hp i).2])

theorem cov_comm (p : (V → Bool) → ℝ) (i j : V) : cov p i j = cov p j i := by
  rw [cov_eq_sum, cov_eq_sum, mul_comm]
  simp only [and_comm]

/-- A site of zero activity is vacant. -/
theorem hc_vacant (G : SimpleGraph V) {ℓ : V → ℝ} {v : V} (h : ℓ v = 0) {σ : V → Bool}
    (hσ : σ v = true) : hc G ℓ σ = 0 := by
  have : hcW G ℓ σ = 0 := by
    unfold hcW
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [ite_eq_left hσ, h])
    · rfl
  rw [hc, gibbs, this, zero_div]

theorem occ_hc_zero (G : SimpleGraph V) {ℓ : V → ℝ} {v : V} (h : ℓ v = 0) : occ (hc G ℓ) v = 0 := by
  rw [occ_eq_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hσ
  · exact hc_vacant G h hσ
  · rfl

theorem cov_hc_zero (G : SimpleGraph V) {ℓ : V → ℝ} {v : V} (h : ℓ v = 0) (w : V) :
    cov (hc G ℓ) v w = 0 := by
  rw [cov_eq_sum, occ_hc_zero G h, zero_mul, sub_zero]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hσ
  · exact hc_vacant G h hσ.1
  · rfl

theorem isOrd_detOrd (ρ₀ : V → Ord V) : IsOrd (detOrd ρ₀) := fun v => by
  refine ⟨fun ρ => ?_, ?_⟩
  · unfold detOrd; split_ifs <;> norm_num
  · simp [detOrd]

theorem exists_isOrd (V : Type) [Fintype V] [DecidableEq V] : ∃ Ω : V → Ord V → ℝ, IsOrd Ω :=
  ⟨detOrd fun _ => Fintype.equivFin V, isOrd_detOrd _⟩

section Act

variable {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} {r : ℝ}

theorem act_cases (G : SimpleGraph V) (lam : V → ℝ) (r : ℝ) (Y : Rec V) (v : V) :
    act G lam r Y v = 0 ∨ act G lam r Y v = lam v * Real.exp (-r) := by
  unfold act; split_ifs <;> simp

theorem act_sys (hS : Sys G d lam 1) (r : ℝ) (Y : Rec V) :
    Sys G d (act G lam r Y) (Real.exp (-r)) where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg v := by
    rcases act_cases G lam r Y v with h | h <;> rw [h]
    exact mul_nonneg (hS.nonneg v) (Real.exp_pos _).le
  le v := by
    have h1 : lam v ≤ lamC d := by simpa using hS.le v
    have h0 := (hS.nonneg v).trans h1
    rcases act_cases G lam r Y v with h | h <;> rw [h]
    · exact mul_nonneg (Real.exp_pos _).le h0
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem sys_mono {ℓ : V → ℝ} {b b' : ℝ} (hS : Sys G d ℓ b) (h : b ≤ b') : Sys G d ℓ b' where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg := hS.nonneg
  le v := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hS.two_le
    have h0 : 0 ≤ lamC d := div_nonneg (by positivity) (pow_nonneg (by linarith) _)
    exact (hS.le v).trans (mul_le_mul_of_nonneg_right h h0)

theorem act_le (hS : Sys G d lam 1) (hr : 0 ≤ r) (Y : Rec V) (v : V) : act G lam r Y v ≤ lam v := by
  rcases act_cases G lam r Y v with h | h <;> rw [h]
  · exact hS.nonneg v
  · exact mul_le_of_le_one_right (hS.nonneg v) (Real.exp_le_one_iff.2 (by linarith))

end Act

/-- What is known at one record: `ℓ` are the activities, `π` and `ξ` the two posterior laws. -/
structure PostFacts (G : SimpleGraph V) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r B C c₁ : ℝ)
    (Y : Rec V) : Prop where
  col : ∀ j, ∑ i, |cov (post (hc G lam) r Y) i j| ≤ C / r * var1 (post (hc G lam) r Y) j
  var_nonneg : ∀ j, 0 ≤ var1 (post (hc G lam) r Y) j
  var_le : ∀ j, var1 (post (hc G lam) r Y) j ≤ act G lam r Y j
  le_var : ∀ j, c₁ * act G lam r Y j ≤ var1 (post (hc G lam) r Y) j
  small_sq : ∑ i, small B ν (hc G lam) r Y i ^ 2 / act G lam r Y i ≤
    C / r * kl (post ν r Y) (post (hc G lam) r Y)
  small_free : ∀ i, act G lam r Y i = 0 → small B ν (hc G lam) r Y i = 0
  big_abs : ∑ i, |big B ν (hc G lam) r Y i| ≤ C * kl (post ν r Y) (post (hc G lam) r Y)

theorem postFacts (hB : PosteriorBridge) (hW : WeightedSplit) (hI : InfluenceBound)
    (hC : SubcriticalInfluence) (hM : MarginalBounds) :
    ∃ B C c₁ : ℝ, 2 < B ∧ 0 < C ∧ 0 < c₁ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (d : ℕ) (lam : V → ℝ) (ν : (V → Bool) → ℝ) (r : ℝ), Sys G d lam 1 →
      SubLaw (hcW G lam) ν → 0 < r → r ≤ 1 → ∀ Y, Good ν Y → PostFacts G lam ν r B C c₁ Y := by
  obtain ⟨B, C₁, hB2, hC₁, hW⟩ := hW
  obtain ⟨_, C₂, _, hC₂, hC⟩ := hC
  obtain ⟨c, _, hcp, _, hM⟩ := hM
  refine ⟨B, max C₁ C₂, c * c, hB2, lt_max_of_lt_left hC₁, by positivity, ?_⟩
  intro V _ _ G d lam ν r hS hν hr hr1 Y hY
  obtain ⟨X, S, E, hX, hYe⟩ := hY
  have hbr := hB V G d lam ν r hS hν hr.le X S E hX
  rw [← hYe] at hbr
  obtain ⟨-, hsub, hkl, hfree, hfix, hcov, -⟩ := hbr
  set ℓ := act G lam r Y with hℓ
  set π := post (hc G lam) r Y with hπ
  set ξ := post ν r Y with hξ
  have hSℓ : Sys G d ℓ (Real.exp (-r)) := act_sys hS r Y
  have hD0 : 0 ≤ kl ξ π := by
    rw [← hkl]
    exact Shared.kl_nonneg_of_ac hsub.toIsLaw (hc_isLaw G hSℓ.nonneg) fun σ h =>
      hsub.supp σ ((hc_eq_zero G hSℓ.nonneg σ).1 h)
  have hvar : ∀ j, var1 π j = var1 (hc G ℓ) j := fun j => by
    rw [← cov_self, ← cov_self, hcov]
  have hMj := fun j => hM V G d ℓ (sys_mono hSℓ (by
    exact Real.exp_le_exp.2 (by linarith))) j
  have hocc0 : ∀ i, ℓ i = 0 → occ ξ i = occ π i := hfix
  have hdisc : ∀ i, ℓ i = 0 → disc ν (hc G lam) r Y i = 0 := fun i hi =>
    sub_eq_zero.2 (hfix i hi)
  obtain ⟨hw1, hw2, -⟩ := hW V G d ℓ (freeLaw Y ξ) r hr hr1 hSℓ hsub
  rw [hkl] at hw1 hw2
  have hC₁le : C₁ ≤ max C₁ C₂ := le_max_left _ _
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, fun i hi => ?_, ?_⟩
  · -- columns of the covariance matrix
    change ∑ i, |cov π i j| ≤ max C₁ C₂ / r * var1 π j
    simp only [hcov, hvar]
    by_cases hj : ℓ j = 0
    · have h1 : ∀ i, cov (hc G ℓ) i j = 0 := fun i => by rw [cov_comm, cov_hc_zero G hj]
      have h2 : var1 (hc G ℓ) j = 0 := by rw [var1, occ_hc_zero G hj, zero_mul]
      simp [h1, h2]
    · obtain ⟨Ω, hΩ⟩ := exists_isOrd V
      have h1 := hI V G ℓ Ω hSℓ.nonneg hΩ j hj
      have h2 := (hC V G d ℓ Ω r hr hr1 (sys_mono hSℓ (Real.exp_le_exp.2 (by linarith))) hΩ).2
        (∅, j) (Fintype.card V)
      have h3 := var1_nonneg (hc_isLaw G hSℓ.nonneg) j
      calc ∑ i, |cov (hc G ℓ) i j| = ∑ i, |cov (hc G ℓ) j i| :=
            Finset.sum_congr rfl fun i _ => by rw [cov_comm]
        _ ≤ var1 (hc G ℓ) j * (C₂ / r) := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
        _ ≤ var1 (hc G ℓ) j * (max C₁ C₂ / r) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right _ _) hr.le) h3
        _ = _ := mul_comm _ _
  · rw [hvar]; exact var1_nonneg (hc_isLaw G hSℓ.nonneg) j
  · rw [hvar]
    obtain ⟨-, h2, -, -, -⟩ := hMj j
    have h3 := occ_mem (hc_isLaw G hSℓ.nonneg) j
    exact (mul_le_of_le_one_right h3.1 (by linarith [h3.1])).trans h2
  · rw [hvar]
    obtain ⟨h1, -, -, -, h5⟩ := hMj j
    have h3 := occ_mem (hc_isLaw G hSℓ.nonneg) j
    calc c * c * ℓ j = c * ℓ j * c := by ring
      _ ≤ occ (hc G ℓ) j * (1 - occ (hc G ℓ) j) := mul_le_mul h1 h5 hcp.le h3.1
  · -- the small part
    have e : ∀ i, small B ν (hc G lam) r Y i ^ 2 / ℓ i =
        if ℓ i ≠ 0 ∧ occ (freeLaw Y ξ) i ≤ B * occ (hc G ℓ) i then
          (occ (freeLaw Y ξ) i - occ (hc G ℓ) i) ^ 2 / ℓ i else 0 := by
      intro i
      by_cases hi : ℓ i = 0
      · simp [hi]
      · obtain ⟨h1, h2⟩ := hfree i hi
        unfold small disc
        rw [← hπ, ← hξ, h1, h2]
        by_cases h : B * occ (hc G ℓ) i < occ (freeLaw Y ξ) i
        · rw [ite_eq_left h, ite_eq_right fun k => absurd k.2 (not_le.2 h)]; simp
        · rw [ite_eq_right h, ite_eq_left ⟨hi, not_lt.1 h⟩]
    change ∑ i, small B ν (hc G lam) r Y i ^ 2 / ℓ i ≤ _
    simp only [e]
    rw [← Finset.sum_filter]
    refine hw1.trans (mul_le_mul_of_nonneg_right ?_ hD0)
    exact div_le_div_of_nonneg_right hC₁le hr.le
  · unfold small; rw [hdisc i hi]; split_ifs <;> rfl
  · -- the big part
    have e : ∀ i, |big B ν (hc G lam) r Y i| ≤
        if B * occ (hc G ℓ) i < occ (freeLaw Y ξ) i then
          |occ (freeLaw Y ξ) i - occ (hc G ℓ) i| else 0 := by
      intro i
      by_cases hi : ℓ i = 0
      · have : big B ν (hc G lam) r Y i = 0 := by unfold big; rw [hdisc i hi]; split_ifs <;> rfl
        rw [this, abs_zero]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
      · obtain ⟨h1, h2⟩ := hfree i hi
        unfold big disc
        rw [← hπ, ← hξ, h1, h2]
        split_ifs <;> simp
    refine (Finset.sum_le_sum fun i _ => e i).trans ?_
    rw [← Finset.sum_filter]
    exact hw2.trans (mul_le_mul_of_nonneg_right hC₁le hD0)

end CriticalMixing.HardCoreUpper.Rounds
