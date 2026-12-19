import CriticalMixing.HardCore.Upper.Rounds.Posterior

/-!
# Exchanging the order of conditioning

Two rounds of reveals, of density `t` and then `θ` outside the first set, give a union `W` of density
`t + (1 - t) θ`, in which every site is independently of the second round with probability
`β = (1 - t) θ / (t + (1 - t) θ)`. Nothing here involves the configuration.

* `merge_coins`: this identity for the coins.
* `exchange`: the sum over `(X, S, B)` equals the sum over `(X, W, B ⊆ W)`. This is the only place
  where the order of conditioning changes.
* `thin_le`: an event that has probability at most `ε` given every merged record costs a factor `ε`
  against any nonnegative function of the merged record.
* `fresh_kl_le`: the second round does not increase the expected divergence.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Linearity and monotonicity of the two expectations -/

section Linear

variable (ν : (V → Bool) → ℝ) (t r θ : ℝ)

theorem recE_mul (c : ℝ) (f : Rec V → ℝ) : recE ν t r (fun Y => c * f Y) = c * recE ν t r f := by
  simp only [recE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem recE_add (f g : Rec V → ℝ) :
    recE ν t r (fun Y => f Y + g Y) = recE ν t r f + recE ν t r g := by
  simp only [recE, mul_add, Finset.sum_add_distrib]

theorem recE_sum {ι : Type*} (s : Finset ι) (f : ι → Rec V → ℝ) :
    recE ν t r (fun Y => ∑ i ∈ s, f i Y) = ∑ i ∈ s, recE ν t r (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [recE]
  | insert i s hi ih => simp only [Finset.sum_insert hi, recE_add, ih]

theorem recE_mono {ν : (V → Bool) → ℝ} {t r : ℝ} (hν : ∀ X, 0 ≤ ν X) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hr : 0 ≤ r) {f g : Rec V → ℝ} (h : ∀ Y, Good ν Y → f Y ≤ g Y) :
    recE ν t r f ≤ recE ν t r g := by
  have hq0 : 0 ≤ 1 - Real.exp (-r) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hr); linarith
  have hq1 : 1 - Real.exp (-r) ≤ 1 := by linarith [Real.exp_pos (-r)]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : ν X = 0
  · simp [hX]
  refine mul_le_mul_of_nonneg_left ?_ (hν X)
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (bern_nn h0 h1 _ _)
  exact Finset.sum_le_sum fun E _ =>
    mul_le_mul_of_nonneg_left (h _ ⟨X, S, E, hX, rfl⟩) (bern_nn hq0 hq1 _ _)

theorem fresh_eq (Y : Rec V) (f : (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y f = ∑ X, post ν r Y X * avg θ (Y.S)ᶜ (f X) := rfl

theorem fresh_add (Y : Rec V) (f g : (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y (fun X B => f X B + g X B) = fresh ν r θ Y f + fresh ν r θ Y g := by
  simp only [fresh_eq, avg_add, mul_add, Finset.sum_add_distrib]

theorem fresh_mul (Y : Rec V) (c : ℝ) (f : (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y (fun X B => c * f X B) = c * fresh ν r θ Y f := by
  simp only [fresh_eq, avg_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fresh_sum {ι : Type*} (Y : Rec V) (s : Finset ι) (f : ι → (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y (fun X B => ∑ i ∈ s, f i X B) = ∑ i ∈ s, fresh ν r θ Y (f i) := by
  simp only [fresh_eq, avg_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The second round as an average over the revealed set outside. -/
theorem fresh_swap (Y : Rec V) (f : (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y f = avg θ (Y.S)ᶜ fun B => ∑ X, post ν r Y X * f X B := by
  simp only [fresh_eq, avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {ν} {r θ}

theorem fresh_mono (hν : ∀ X, 0 ≤ ν X) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Y : Rec V} (hY : Good ν Y)
    {f g : (V → Bool) → Finset V → ℝ}
    (h : ∀ X, post ν r Y X ≠ 0 → ∀ B ⊆ (Y.S)ᶜ, f X B ≤ g X B) :
    fresh ν r θ Y f ≤ fresh ν r θ Y g := by
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : post ν r Y X = 0
  · simp [hX]
  · exact mul_le_mul_of_nonneg_left (avg_mono h0 h1 (h X hX)) ((post_isLaw hν hY).nonneg X)

theorem fresh_const (hν : ∀ X, 0 ≤ ν X) {Y : Rec V} (hY : Good ν Y) (c : ℝ) :
    fresh ν r θ Y (fun _ _ => c) = c := by
  simp only [fresh_eq, avg_const, ← Finset.sum_mul, (post_isLaw hν hY).sum_eq_one, one_mul]

theorem fresh_nonneg (hν : ∀ X, 0 ≤ ν X) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Y : Rec V} (hY : Good ν Y)
    {f : (V → Bool) → Finset V → ℝ} (h : ∀ X, post ν r Y X ≠ 0 → ∀ B ⊆ (Y.S)ᶜ, 0 ≤ f X B) :
    0 ≤ fresh ν r θ Y f :=
  (fresh_const hν hY (r := r) (θ := θ) 0).symm.trans_le (fresh_mono hν h0 h1 hY h)

/-- Cauchy--Schwarz for the second round. -/
theorem fresh_mul_sq_le (hν : ∀ X, 0 ≤ ν X) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Y : Rec V} (hY : Good ν Y)
    (f g : (V → Bool) → Finset V → ℝ) :
    fresh ν r θ Y (fun X B => f X B * g X B) ^ 2 ≤
      fresh ν r θ Y (fun X B => f X B ^ 2) * fresh ν r θ Y fun X B => g X B ^ 2 := by
  have hp := (post_isLaw (r := r) hν hY).nonneg
  have e : ∀ F : (V → Bool) → Finset V → ℝ, fresh ν r θ Y F =
      ∑ x ∈ (univ : Finset (V → Bool)) ×ˢ (Y.S)ᶜ.powerset,
        post ν r Y x.1 * bern θ (Y.S)ᶜ x.2 * F x.1 x.2 := by
    intro F
    rw [Finset.sum_product]
    simp only [fresh, Finset.mul_sum, mul_assoc]
  rw [e, e, e]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · exact fun x _ => mul_nonneg (mul_nonneg (hp _) (bern_nn h0 h1 _ _)) (sq_nonneg _)
  · exact fun x _ => mul_nonneg (mul_nonneg (hp _) (bern_nn h0 h1 _ _)) (sq_nonneg _)
  · intro x _; exact le_of_eq (by ring)

end Linear

/-! ## The exchange -/

theorem bern_eq_univ (p : ℝ) (A B : Finset V) :
    bern p A B = ∏ v, if v ∈ A then (if v ∈ B then p else 1 - p) else 1 := by
  rw [bern, Finset.prod_ite_mem, Finset.univ_inter]

theorem merge_weight {t θ : ℝ} (h : t + (1 - t) * θ ≠ 0) {S B : Finset V} (hB : B ⊆ Sᶜ) :
    bern t univ S * bern θ Sᶜ B = bern (t + (1 - t) * θ) univ (S ∪ B) *
      bern ((1 - t) * θ / (t + (1 - t) * θ)) (S ∪ B) B := by
  simp only [bern_eq_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv : v ∈ B → v ∉ S := fun h => Finset.mem_compl.1 (hB h)
  by_cases h1 : v ∈ S <;> by_cases h2 : v ∈ B
  · exact absurd h1 (hv h2)
  · simp only [Finset.mem_univ, Finset.mem_compl, Finset.mem_union, h1, h2, ite_true, ite_false,
      not_true, true_or]
    field_simp; ring
  · simp only [Finset.mem_univ, Finset.mem_compl, Finset.mem_union, h1, h2, ite_true, ite_false,
      not_false_iff, or_true]
    field_simp
  · simp only [Finset.mem_univ, Finset.mem_compl, Finset.mem_union, h1, h2, ite_true, ite_false,
      not_false_iff, or_self]
    ring

/-- **Merging two rounds of coins.** -/
theorem merge_coins {t θ : ℝ} (h : t + (1 - t) * θ ≠ 0) (H : Finset V → Finset V → ℝ) :
    ∑ S : Finset V, bern t univ S * avg θ Sᶜ (H S) =
      ∑ W : Finset V, bern (t + (1 - t) * θ) univ W *
        avg ((1 - t) * θ / (t + (1 - t) * θ)) W fun B => H (W \ B) B := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 ∪ x.2, x.2⟩) (fun x _ => ⟨x.1 \ x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact Finset.subset_union_right
  · intro x _
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset]
    intro v hv
    simp [hv]
  · rintro ⟨S, B⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hx
    have : Disjoint S B := (Finset.disjoint_right.2 fun v hv => Finset.mem_compl.1 (hx hv))
    simp only [Finset.union_sdiff_cancel_right this]
  · rintro ⟨W, B⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hx
    simp only [Finset.sdiff_union_of_subset hx]
  · rintro ⟨S, B⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hx
    have : Disjoint S B := (Finset.disjoint_right.2 fun v hv => Finset.mem_compl.1 (hx hv))
    simp only [Finset.union_sdiff_cancel_right this, ← mul_assoc, merge_weight h hx]

/-- Drawing the record and then the configuration from the posterior gives the original joint law. -/
theorem recE_post {ν : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) (t r : ℝ)
    (f : Rec V → (V → Bool) → ℝ) :
    recE ν t r (fun Y => ∑ X, post ν r Y X * f Y X) =
      ∑ X, ν X * ∑ S : Finset V, bern t univ S *
        ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E * f (obs X S E) X := by
  have e : ∀ Y : Rec V, mass ν r Y * ∑ X, post ν r Y X * f Y X =
      ∑ X, ν X * (lik r Y X * f Y X) := by
    intro Y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [post_eq]
    by_cases h0 : mass ν r Y = 0
    · have hz : ν X * lik r Y X = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun X _ => mul_nonneg (hν X) (lik_nonneg r Y X)).1
          h0 X (Finset.mem_univ X)
      rw [h0, zero_mul, ← mul_assoc, hz, zero_mul]
    · field_simp
  rw [recE_eq]
  simp only [e, sumOR_sum, sumOR_mul]
  have e2 : ∀ (X : V → Bool) (S : Finset V),
      ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E * f (obs X S E) X =
        sumOR r S fun Y => lik r Y X * f Y X := fun X S => sum_obs r X S fun Y => f Y X
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The exchange of conditioning.** On the left the first record is drawn, then the configuration
from its posterior, then the second round. On the right the configuration, the merged record and the
report coins come first, and the colours last. -/
theorem exchange {ν : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) {t θ : ℝ} (r : ℝ)
    (h : t + (1 - t) * θ ≠ 0) (H : Rec V → Rec V → Finset V → ℝ) :
    recE ν t r (fun Y => fresh ν r θ Y fun X B => H Y (Y.add X B) B) =
      ∑ X, ν X * ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E *
        ∑ W : Finset V, bern (t + (1 - t) * θ) univ W *
          avg ((1 - t) * θ / (t + (1 - t) * θ)) W fun B =>
            H (obs X (W \ B) E) (obs X W E) B := by
  simp only [fresh_eq]
  rw [recE_post hν t r fun Y X => avg θ (Y.S)ᶜ fun B => H Y (Y.add X B) B]
  refine Finset.sum_congr rfl fun X _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  have e1 : ∀ S : Finset V, bern t univ S * (bern (1 - Real.exp (-r)) univ E *
      avg θ ((obs X S E).S)ᶜ fun B => H (obs X S E) ((obs X S E).add X B) B) =
      bern (1 - Real.exp (-r)) univ E * (bern t univ S *
        avg θ Sᶜ fun B => H (obs X S E) (obs X (S ∪ B) E) B) := by
    intro S
    simp only [add_obs]
    change bern t univ S * (_ * avg θ Sᶜ _) = _
    ring
  simp only [e1]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    merge_coins h fun S B => H (obs X S E) (obs X (S ∪ B) E) B]
  congr 1
  refine Finset.sum_congr rfl fun W _ => ?_
  congr 1
  exact avg_congr fun B hB => by rw [Finset.sdiff_union_of_subset hB]

/-- **An event that is unlikely given every merged record.** -/
theorem thin_le {ν : (V → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) {t θ r ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 ≤ r) (P : Rec V → Rec V → Finset V → Prop) (g : Rec V → ℝ)
    (hg : ∀ Y, Good ν Y → 0 ≤ g Y)
    (hP : ∀ X (W E : Finset V), ν X ≠ 0 → avg ((1 - t) * θ / (t + (1 - t) * θ)) W
      (fun B => if P (obs X (W \ B) E) (obs X W E) B then 1 else 0) ≤ ε) :
    recE ν t r (fun Y => fresh ν r θ Y fun X B =>
        g (Y.add X B) * if P Y (Y.add X B) B then 1 else 0) ≤
      ε * recE ν t r fun Y => fresh ν r θ Y fun X B => g (Y.add X B) := by
  have h2 : 0 ≤ (1 - t) * θ := mul_nonneg (by linarith) hθ0
  have hϖ1 : t + (1 - t) * θ ≤ 1 := by nlinarith
  have hϖ : t + (1 - t) * θ ≠ 0 := by linarith
  have hq0 : 0 ≤ 1 - Real.exp (-r) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hr); linarith
  have hq1 : 1 - Real.exp (-r) ≤ 1 := by linarith [Real.exp_pos (-r)]
  rw [exchange hν r hϖ fun Y Y' B => g Y' * if P Y Y' B then 1 else 0,
    exchange hν r hϖ fun _ Y' _ => g Y']
  simp only [avg_mul, avg_const, Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun E _ => Finset.sum_le_sum fun W _ => ?_
  by_cases hX : ν X = 0
  · simp [hX]
  have h3 := mul_le_mul_of_nonneg_left (hP X W E hX) (hg _ ⟨X, W, E, hX, rfl⟩)
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hν X) (mul_nonneg (bern_nn hq0 hq1 univ E)
    (bern_nn (by linarith) hϖ1 univ W)))
  calc _ = ν X * (bern (1 - Real.exp (-r)) univ E * bern (t + (1 - t) * θ) univ W) *
        (g (obs X W E) * avg ((1 - t) * θ / (t + (1 - t) * θ)) W
          fun B => if P (obs X (W \ B) E) (obs X W E) B then 1 else 0) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-- **The second round does not increase the expected divergence.** -/
theorem fresh_kl_le {ν μ : (V → Bool) → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hs : ∀ X, μ X = 0 → ν X = 0) {r θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Y : Rec V}
    (hY : Good ν Y) :
    fresh ν r θ Y (fun X B => kl (post ν r (Y.add X B)) (post μ r (Y.add X B))) ≤
      kl (post ν r Y) (post μ r Y) := by
  rw [fresh_swap]
  refine (avg_mono h0 h1 fun B _ => kl_add_le hμ hν hs hY B).trans ?_
  rw [avg_const]

end CriticalMixing.HardCoreUpper.Rounds
