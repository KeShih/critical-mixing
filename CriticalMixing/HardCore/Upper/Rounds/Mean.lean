import CriticalMixing.HardCore.Upper.Rounds.SecondRound

/-!
# Lemma 7.2

The vectors are `u = respMean κ small` and `v = respMean κ big`, where `κ` are the weights of
`reveal_weights`. Their norms follow from the two operator bounds for the response matrix at every
intermediate record, and from the fact that the expected divergence does not increase.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V] {ν μ : (V → Bool) → ℝ} {r θ : ℝ} {Y : Rec V}

/-- Averages over the intermediate records. -/
theorem interp_le (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y)
    {κ : Finset V → ℝ} (hκ0 : ∀ B, 0 ≤ κ B) {K M : ℝ}
    (hK : ∑ B ∈ (Y.S)ᶜ.powerset, κ B ≤ K) (hM : 0 ≤ M) (F : Finset V → (V → Bool) → ℝ)
    (hF : ∀ B X, post ν r Y X ≠ 0 →
      F B X ≤ M * kl (post ν r (Y.add X B)) (post μ r (Y.add X B))) :
    ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ X, post ν r Y X * F B X ≤
      K * (M * kl (post ν r Y) (post μ r Y)) := by
  have hp := post_isLaw (r := r) hν.nonneg hY
  have hD : 0 ≤ kl (post ν r Y) (post μ r Y) :=
    Shared.kl_nonneg_of_ac hp (post_isLaw hμ.nonneg (good_mono hs hY))
      (post_supp hμ.nonneg hs (good_mono hs hY))
  have h1 : ∀ B, ∑ X, post ν r Y X * F B X ≤ M * kl (post ν r Y) (post μ r Y) := by
    intro B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kl_add_le (r := r) hμ hν hs hY B) hM)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    by_cases h0 : post ν r Y X = 0
    · simp [h0]
    · calc post ν r Y X * F B X ≤ post ν r Y X *
            (M * kl (post ν r (Y.add X B)) (post μ r (Y.add X B))) :=
            mul_le_mul_of_nonneg_left (hF B X h0) (hp.nonneg X)
        _ = _ := by ring
  calc ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ X, post ν r Y X * F B X ≤
        ∑ B ∈ (Y.S)ᶜ.powerset, κ B * (M * kl (post ν r Y) (post μ r Y)) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (h1 B) (hκ0 B)
    _ = (∑ B ∈ (Y.S)ᶜ.powerset, κ B) * (M * kl (post ν r Y) (post μ r Y)) := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (mul_nonneg hM hD)

/-- The `ℓ¹` bound. -/
theorem respMean_l1 (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y)
    {κ : Finset V → ℝ} (hκ0 : ∀ B, 0 ≤ κ B) {K M R : ℝ}
    (hK : ∑ B ∈ (Y.S)ᶜ.powerset, κ B ≤ K) (hM : 0 ≤ M) (hR : 0 ≤ R) (x : Rec V → V → ℝ)
    (hv : ∀ Y', Good ν Y' → ∀ j, 0 ≤ var1 (post μ r Y') j)
    (hc : ∀ Y', Good ν Y' → ∀ j, ∑ i, |cov (post μ r Y') i j| ≤ R * var1 (post μ r Y') j)
    (hx : ∀ Y', Good ν Y' → ∑ j, |x Y' j| ≤ M * kl (post ν r Y') (post μ r Y')) :
    ∑ i, |respMean ν μ r Y κ x i| ≤ K * (R * M * kl (post ν r Y) (post μ r Y)) := by
  have hp := post_isLaw (r := r) hν.nonneg hY
  refine le_trans ?_ (interp_le hμ hν hs hY hκ0 hK (mul_nonneg hR hM)
    (fun B X => ∑ i, |∑ j ∈ (Y.S)ᶜ \ B, resp μ r (Y.add X B) i j * x (Y.add X B) j|) ?_)
  · have e : ∀ i, |respMean ν μ r Y κ x i| ≤ ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ X, post ν r Y X *
        |∑ j ∈ (Y.S)ᶜ \ B, resp μ r (Y.add X B) i j * x (Y.add X B) j| := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
      rw [abs_mul, abs_of_nonneg (hκ0 B)]
      refine mul_le_mul_of_nonneg_left ?_ (hκ0 B)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp.nonneg X)]
    refine (Finset.sum_le_sum fun i _ => e i).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  · intro B X h0
    have hG := good_of_post h0 B
    refine (op_l1 (hv _ hG) hR (hc _ hG) _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx _ hG) hR

/-- Cauchy--Schwarz over the intermediate records. -/
theorem respMean_sq (hν : IsLaw ν) (hY : Good ν Y) {κ : Finset V → ℝ} (hκ0 : ∀ B, 0 ≤ κ B) {K : ℝ}
    (hK : ∑ B ∈ (Y.S)ᶜ.powerset, κ B ≤ K) (x : Rec V → V → ℝ) (i : V) :
    respMean ν μ r Y κ x i ^ 2 ≤ K * ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ X, post ν r Y X *
      (∑ j ∈ (Y.S)ᶜ \ B, resp μ r (Y.add X B) i j * x (Y.add X B) j) ^ 2 := by
  have hp := post_isLaw (r := r) hν.nonneg hY
  set g : Finset V → (V → Bool) → ℝ := fun B X =>
    ∑ j ∈ (Y.S)ᶜ \ B, resp μ r (Y.add X B) i j * x (Y.add X B) j with hg
  have h1 : ∀ B, (∑ X, post ν r Y X * g B X) ^ 2 ≤ ∑ X, post ν r Y X * g B X ^ 2 := by
    intro B
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (V → Bool))
      (r := fun X => post ν r Y X * g B X) (f := fun X => post ν r Y X)
      (g := fun X => post ν r Y X * g B X ^ 2) (fun X _ => hp.nonneg X)
      (fun X _ => mul_nonneg (hp.nonneg X) (sq_nonneg _)) (fun X _ => le_of_eq (by ring))
    rwa [hp.sum_eq_one, one_mul] at this
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Y.S)ᶜ.powerset
    (r := fun B => κ B * ∑ X, post ν r Y X * g B X) (f := κ)
    (g := fun B => κ B * ∑ X, post ν r Y X * g B X ^ 2) (fun B _ => hκ0 B)
    (fun B _ => mul_nonneg (hκ0 B)
      (Finset.sum_nonneg fun X _ => mul_nonneg (hp.nonneg X) (sq_nonneg _)))
    (fun B _ => by
      have := mul_le_mul_of_nonneg_left (h1 B) (mul_nonneg (hκ0 B) (hκ0 B))
      calc _ = κ B * κ B * (∑ X, post ν r Y X * g B X) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring)
  refine h2.trans (mul_le_mul_of_nonneg_right hK ?_)
  exact Finset.sum_nonneg fun B _ => mul_nonneg (hκ0 B)
    (Finset.sum_nonneg fun X _ => mul_nonneg (hp.nonneg X) (sq_nonneg _))

/-- The response vanishes in the rows of fixed sites. -/
theorem resp_row_zero {w : V → ℝ} {R : ℝ}
    (hv : ∀ j, 0 ≤ var1 (post μ r Y) j)
    (hc : ∀ j, ∑ i, |cov (post μ r Y) i j| ≤ R * var1 (post μ r Y) j)
    (hvw : ∀ j, var1 (post μ r Y) j ≤ w j) {i : V} (hi : w i = 0) (j : V) : resp μ r Y i j = 0 := by
  have h1 : var1 (post μ r Y) i = 0 := le_antisymm (hi ▸ hvw i) (hv i)
  have h2 := hc i
  rw [h1, mul_zero] at h2
  have h3 := (Finset.single_le_sum (f := fun k => |cov (post μ r Y) k i|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans h2
  have h4 : cov (post μ r Y) j i = 0 := abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))
  rw [resp, cov_comm, h4, zero_div]

/-- **Lemma 7.2.** -/
theorem secondRoundMean (hW : WeightedSplit) (hB : PosteriorBridge) (hI : InfluenceBound)
    (hC : SubcriticalInfluence) (hM : MarginalBounds) : SecondRoundMean := by
  obtain ⟨B, C, c₁, hB2, hC0, hc₁, hfacts⟩ := postFacts hB hW hI hC hM
  refine ⟨4 * C ^ 3 / c₁ + 2 * C ^ 2, by positivity, ?_⟩
  intro V _ _ G d lam ν r θ hS hν hr hr1 hθ0 hθ1 X₀ S E hX₀
  have hY : Good ν (obs X₀ S E) := ⟨X₀, S, E, hX₀, rfl⟩
  have hμ : IsLaw (hc G lam) := hc_isLaw G hS.nonneg
  have hs : ∀ X, hc G lam X = 0 → ν X = 0 := fun X h =>
    hν.supp X ((hc_eq_zero G hS.nonneg X).1 h)
  set Y := obs X₀ S E with hYd
  have hf := fun Y' hY' => hfacts V G d lam ν r hS hν hr hr1 Y' hY'
  have hD : 0 ≤ kl (post ν r Y) (post (hc G lam) r Y) :=
    Shared.kl_nonneg_of_ac (post_isLaw hν.nonneg hY) (post_isLaw hμ.nonneg (good_mono hs hY))
      (post_supp hμ.nonneg hs (good_mono hs hY))
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := reveal_weights (Y.S)ᶜ hθ0 hθ1
  have hR : 0 ≤ C / r := by positivity
  intro Y' μ D
  refine ⟨respMean ν μ r Y κ (small B ν μ r), respMean ν μ r Y κ (big B ν μ r), fun i => ?_,
    fun i hi => ?_, ?_, ?_⟩
  · have e : disc ν μ r = fun Y' j => small B ν μ r Y' j + big B ν μ r Y' j := by
      funext Y' j; exact disc_split B ν μ r Y' j
    have h := disc_sub_fresh (r := r) (θ := θ) hμ hν.toIsLaw hs hY hκ i
    refine h.trans ?_
    rw [← respMean_add]
    exact congrArg (fun x => respMean ν μ r Y κ x i) e
  · refine Finset.sum_eq_zero fun B' _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro X _
    by_cases h0 : post ν r Y X = 0
    · rw [h0, zero_mul]
    · have hG := hf _ (good_of_post h0 B')
      have ha : act G lam r (Y.add X B') i = 0 := by
        rcases act_cases G lam r (Y.add X B') i with h | h <;> rw [h]
        rw [hi, zero_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [resp_row_zero hG.var_nonneg hG.col hG.var_le ha j, zero_mul]
  · -- the weighted square norm
    have h1 : ∀ i, respMean ν μ r Y κ (small B ν μ r) i ^ 2 / lam i ≤ 2 * θ *
        ∑ B' ∈ (Y.S)ᶜ.powerset, κ B' * ∑ X, post ν r Y X *
          ((∑ j ∈ (Y.S)ᶜ \ B', resp μ r (Y.add X B') i j * small B ν μ r (Y.add X B') j) ^ 2 /
            act G lam r (Y.add X B') i) := by
      intro i
      refine (div_le_div_of_nonneg_right (respMean_sq hν.toIsLaw hY hκ0 hκ1 _ i)
        (hS.nonneg i)).trans ?_
      rw [mul_div_assoc, Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B' _ => ?_) (by positivity)
      rw [mul_div_assoc, Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X _ => ?_) (hκ0 B')
      by_cases h0 : post ν r Y X = 0
      · simp [h0]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ((post_isLaw hν.nonneg hY).nonneg X)
      have hG := hf _ (good_of_post h0 B')
      by_cases ha : act G lam r (Y.add X B') i = 0
      · have hz : ∑ j ∈ (Y.S)ᶜ \ B', resp μ r (Y.add X B') i j * small B ν μ r (Y.add X B') j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [resp_row_zero hG.var_nonneg hG.col hG.var_le ha j, zero_mul]
        simp only [hz]; simp
      · exact div_le_div_of_nonneg_left (sq_nonneg _)
          (((act_sys hS r _).nonneg i).lt_of_ne (Ne.symm ha)) (act_le hS hr.le _ i)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum]
    have h2 := interp_le (r := r) hμ hν.toIsLaw hs hY hκ0 hκ1
      (show 0 ≤ (C / r) ^ 2 / c₁ * (C / r) by positivity)
      (fun B' X => ∑ i, (∑ j ∈ (Y.S)ᶜ \ B',
        resp μ r (Y.add X B') i j * small B ν μ r (Y.add X B') j) ^ 2 /
          act G lam r (Y.add X B') i) (fun B' X h0 => by
        have hG := hf _ (good_of_post h0 B')
        refine (op_l2 hG.var_nonneg hR hG.col (cov_comm _) hc₁ hG.var_le hG.le_var _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hG.small_sq (by positivity))
    have h3 : ∑ i, ∑ B' ∈ (Y.S)ᶜ.powerset, κ B' * ∑ X, post ν r Y X *
          ((∑ j ∈ (Y.S)ᶜ \ B', resp μ r (Y.add X B') i j * small B ν μ r (Y.add X B') j) ^ 2 /
            act G lam r (Y.add X B') i) =
        ∑ B' ∈ (Y.S)ᶜ.powerset, κ B' * ∑ X, post ν r Y X * ∑ i, (∑ j ∈ (Y.S)ᶜ \ B',
          resp μ r (Y.add X B') i j * small B ν μ r (Y.add X B') j) ^ 2 /
            act G lam r (Y.add X B') i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B' _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have e : 2 * θ * (2 * θ * ((C / r) ^ 2 / c₁ * (C / r) *
        kl (post ν r Y) (post μ r Y))) = 4 * C ^ 3 / c₁ * θ ^ 2 / r ^ 3 * D := by
      change _ = 4 * C ^ 3 / c₁ * θ ^ 2 / r ^ 3 * kl (post ν r Y) (post μ r Y)
      field_simp; ring
    rw [e]
    have hD' : 0 ≤ D := hD
    gcongr
    have : 0 ≤ 2 * C ^ 2 := by positivity
    linarith
  · refine (respMean_l1 (r := r) hμ hν.toIsLaw hs hY hκ0 hκ1 hC0.le hR (big B ν μ r)
      (fun Y' h => (hf Y' h).var_nonneg) (fun Y' h => (hf Y' h).col)
      (fun Y' h => (hf Y' h).big_abs)).trans ?_
    have e : 2 * θ * (C / r * C * kl (post ν r Y) (post μ r Y)) = 2 * C ^ 2 * θ / r * D := by
      change _ = 2 * C ^ 2 * θ / r * kl (post ν r Y) (post μ r Y)
      field_simp
    rw [e]
    have hD' : 0 ≤ D := hD
    gcongr
    have : 0 ≤ 4 * C ^ 3 / c₁ := by positivity
    linarith

end CriticalMixing.HardCoreUpper.Rounds
