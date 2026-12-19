import CriticalMixing.HardCore.Upper.Rounds.Coins
import CriticalMixing.HardCore.Upper.Density
import CriticalMixing.HardCore.Upper.Basic
import CriticalMixing.Shared.CompareBasic

/-!
# Posterior laws after further reveals

`Good ν Y` says that `Y` is the record of some configuration charged by `ν`. Such a record determines
the report coins that matter: `Y = obs X Y.S Y.R` for every compatible `X`.

* `post_tower`: drawing `X` from the posterior, revealing `B`, and redrawing from the new posterior
  does not change the joint law of the new record and the configuration.
* `kl_add_le`: the expected divergence does not increase when `B` is revealed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The record has positive probability under `ν`. -/
def Good (ν : (V → Bool) → ℝ) (Y : Rec V) : Prop := ∃ X S E, ν X ≠ 0 ∧ Y = obs X S E

theorem compat_obs (X : V → Bool) (S E : Finset V) : Compat (obs X S E) X :=
  ⟨rfl, fun _ hv => (Finset.mem_filter.1 hv).2⟩

/-- A record is determined by its revealed set, its reports and any compatible configuration. -/
theorem obs_of_compat {Y : Rec V} {X : V → Bool} (h : Compat Y X) : obs X Y.S Y.R = Y := by
  refine Rec.ext rfl h.1 ?_
  exact Finset.filter_true_of_mem h.2

theorem add_eq_obs {Y : Rec V} {X : V → Bool} (h : Compat Y X) (B : Finset V) :
    Y.add X B = obs X (Y.S ∪ B) Y.R := by
  refine Rec.ext rfl ?_ ?_
  · change Y.O ∪ _ = _
    rw [← h.1, ← Finset.filter_union]
    rfl
  · exact (Finset.filter_true_of_mem h.2).symm

theorem add_obs (X : V → Bool) (S E B : Finset V) :
    (obs X S E).add X B = obs X (S ∪ B) E := by
  refine Rec.ext rfl ?_ rfl
  change S.filter _ ∪ B.filter _ = (S ∪ B).filter _
  rw [Finset.filter_union]

/-- Compatibility with the enlarged record. -/
theorem compat_add {Y : Rec V} {X X' : V → Bool} {B : Finset V} (h : Compat Y X) :
    Compat (Y.add X B) X' ↔ Compat Y X' ∧ ∀ v ∈ B, X' v = X v := by
  have key : ∀ S : Finset V, (S.filter fun v => X' v = true) = S.filter (fun v => X v = true) ↔
      ∀ v ∈ S, X' v = X v := by
    intro S
    constructor
    · intro hS v hv
      have := congrArg (fun T : Finset V => v ∈ T) hS
      simp only [Finset.mem_filter, hv, true_and, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this
    · intro hS
      exact Finset.filter_congr fun v hv => by rw [hS v hv]
  have e1 : Compat (Y.add X B) X' ↔
      (∀ v ∈ Y.S ∪ B, X' v = X v) ∧ ∀ v ∈ Y.R, X' v = true := by
    rw [add_eq_obs h, Compat, ← key]
    refine and_congr Iff.rfl ?_
    change (∀ v ∈ Y.R.filter _, _) ↔ _
    rw [Finset.filter_true_of_mem h.2]
  have e2 : Compat Y X' ↔ (∀ v ∈ Y.S, X' v = X v) ∧ ∀ v ∈ Y.R, X' v = true := by
    rw [Compat, ← h.1, key]
  rw [e1, e2, Finset.forall_mem_union]
  tauto

theorem lik_add {Y : Rec V} {X : V → Bool} (h : Compat Y X) (r : ℝ) (B : Finset V)
    (X' : V → Bool) :
    lik r (Y.add X B) X' = if ∀ v ∈ B, X' v = X v then lik r Y X' else 0 := by
  unfold lik
  by_cases h1 : Compat Y X' <;> by_cases h2 : ∀ v ∈ B, X' v = X v
  · rw [ite_eq_left ((compat_add h).2 ⟨h1, h2⟩), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right fun h3 => h2 ((compat_add h).1 h3).2, ite_eq_right h2]
  · rw [ite_eq_right fun h3 => h1 ((compat_add h).1 h3).1, ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right fun h3 => h1 ((compat_add h).1 h3).1, ite_eq_right h2]

/-- The enlarged record only depends on the values on `B`. -/
theorem add_congr {Y : Rec V} {X X' : V → Bool} {B : Finset V} (h : ∀ v ∈ B, X' v = X v) :
    Y.add X' B = Y.add X B := by
  refine Rec.ext rfl ?_ rfl
  change Y.O ∪ _ = Y.O ∪ _
  rw [Finset.filter_congr fun v hv => by rw [h v hv]]

section Law

variable {ν μ : (V → Bool) → ℝ} {r : ℝ} {Y : Rec V}

theorem mass_pos (hν : ∀ X, 0 ≤ ν X) (hY : Good ν Y) : 0 < mass ν r Y := by
  obtain ⟨X, S, E, hX, rfl⟩ := hY
  have h1 : 0 < ν X * lik r (obs X S E) X := by
    rw [lik, ite_eq_left (compat_obs X S E)]
    exact mul_pos ((hν X).lt_of_ne (Ne.symm hX)) (Real.exp_pos _)
  exact h1.trans_le (Finset.single_le_sum (f := fun X' => ν X' * lik r (obs X S E) X')
    (fun X' _ => mul_nonneg (hν X') (lik_nonneg r _ X')) (Finset.mem_univ X))

theorem post_isLaw (hν : ∀ X, 0 ≤ ν X) (hY : Good ν Y) : IsLaw (post ν r Y) where
  nonneg X := div_nonneg (mul_nonneg (hν X) (lik_nonneg r Y X)) (mass_nonneg hν r Y)
  sum_eq_one := by
    simp only [post_eq, ← Finset.sum_div]
    exact div_self (mass_pos hν hY).ne'

theorem post_ne_zero {X : V → Bool} (h : post ν r Y X ≠ 0) : ν X ≠ 0 ∧ Compat Y X := by
  rw [post_eq] at h
  have h1 : ν X * lik r Y X ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  refine ⟨left_ne_zero_of_mul h1, ?_⟩
  by_contra hc
  exact right_ne_zero_of_mul h1 (by rw [lik, ite_eq_right hc])

theorem good_of_post {X : V → Bool} (h : post ν r Y X ≠ 0) (B : Finset V) :
    Good ν (Y.add X B) :=
  ⟨X, Y.S ∪ B, Y.R, (post_ne_zero h).1, add_eq_obs (post_ne_zero h).2 B⟩

theorem good_mono (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y) : Good μ Y := by
  obtain ⟨X, S, E, hX, rfl⟩ := hY
  exact ⟨X, S, E, fun h => hX (hs X h), rfl⟩

theorem post_supp (hμ : ∀ X, 0 ≤ μ X) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good μ Y)
    (X : V → Bool) (h : post μ r Y X = 0) : post ν r Y X = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := post_ne_zero h0
  refine (div_pos (mul_pos ((hμ X).lt_of_ne fun h => h1 (hs X h.symm)) ?_)
    (mass_pos (r := r) hμ hY)).ne' h
  rw [lik, ite_eq_left h2]
  exact Real.exp_pos _

/-- The event that the configurations agree on `B`. -/
def agr (B : Finset V) (X X' : V → Bool) : Prop := ∀ v ∈ B, X' v = X v

theorem agr_refl (B : Finset V) (X : V → Bool) : agr B X X := fun _ _ => rfl

/-- The posterior after revealing `B` is the conditional law of the posterior given `X` on `B`. -/
theorem post_add (hν : ∀ X, 0 ≤ ν X) (hY : Good ν Y) {X : V → Bool} (hX : Compat Y X)
    (B : Finset V) (X' : V → Bool) :
    post ν r (Y.add X B) X' = (if agr B X X' then post ν r Y X' else 0) /
      ∑ Z, if agr B X Z then post ν r Y Z else 0 := by
  have hm := (mass_pos (r := r) hν hY).ne'
  have e : ∀ Z, ν Z * lik r (Y.add X B) Z =
      mass ν r Y * if agr B X Z then post ν r Y Z else 0 := by
    intro Z
    rw [lik_add hX]
    unfold agr
    split_ifs
    · rw [post_eq]; field_simp
    · simp
  rw [post_eq, mass]
  simp only [e, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hm]

theorem agr_mass_pos (hν : ∀ X, 0 ≤ ν X) {X : V → Bool} (h : post ν r Y X ≠ 0) (B : Finset V) :
    0 < ∑ Z, if agr B X Z then post ν r Y Z else 0 := by
  have hnn : ∀ Z, 0 ≤ post ν r Y Z := fun Z =>
    div_nonneg (mul_nonneg (hν Z) (lik_nonneg r Y Z)) (mass_nonneg hν r Y)
  have h1 : 0 < if agr B X X then post ν r Y X else 0 := by
    rw [ite_eq_left (agr_refl B X)]
    exact (hnn X).lt_of_ne (Ne.symm h)
  exact h1.trans_le (Finset.single_le_sum
    (f := fun Z => if agr B X Z then post ν r Y Z else 0)
    (fun Z _ => by split_ifs <;> [exact hnn Z; exact le_rfl]) (Finset.mem_univ X))

theorem agr_symm {B : Finset V} {X X' : V → Bool} : agr B X X' ↔ agr B X' X :=
  ⟨fun h v hv => (h v hv).symm, fun h v hv => (h v hv).symm⟩

theorem agr_sum_congr {B : Finset V} {X X' : V → Bool} (h : agr B X X') (f : (V → Bool) → ℝ) :
    (∑ Z, if agr B X' Z then f Z else 0) = ∑ Z, if agr B X Z then f Z else 0 := by
  refine Finset.sum_congr rfl fun Z _ => ?_
  have : agr B X' Z ↔ agr B X Z :=
    ⟨fun k v hv => (k v hv).trans (h v hv), fun k v hv => (k v hv).trans (h v hv).symm⟩
  simp only [this]

/-- **Redrawing after a reveal.** -/
theorem post_tower (hν : ∀ X, 0 ≤ ν X) (hY : Good ν Y) (B : Finset V)
    (f : Rec V → (V → Bool) → ℝ) :
    ∑ X, post ν r Y X * ∑ X', post ν r (Y.add X B) X' * f (Y.add X B) X' =
      ∑ X, post ν r Y X * f (Y.add X B) X := by
  set p := post ν r Y with hp
  have e : ∀ X, p X * ∑ X', post ν r (Y.add X B) X' * f (Y.add X B) X' =
      ∑ X', (if agr B X' X then p X else 0) *
        (p X' / (∑ Z, if agr B X' Z then p Z else 0) * f (Y.add X' B) X') := by
    intro X
    by_cases h0 : p X = 0
    · simp [h0]
    have hX := (post_ne_zero h0).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X' _ => ?_
    rw [post_add hν hY hX]
    by_cases h : agr B X X'
    · rw [ite_eq_left h, ite_eq_left (agr_symm.1 h), agr_sum_congr h, add_congr h]
    · rw [ite_eq_right h, ite_eq_right fun k => h (agr_symm.1 k)]
      ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X' _ => ?_
  rw [← Finset.sum_mul]
  by_cases h0 : p X' = 0
  · simp [h0]
  · have h1 : (∑ Z, if agr B X' Z then p Z else 0) ≠ 0 := (agr_mass_pos hν h0 B).ne'
    rw [← mul_assoc, mul_div_cancel₀ _ h1]

/-- Functions of the new record have the same mean. -/
theorem post_tower_rec (hν : ∀ X, 0 ≤ ν X) (hY : Good ν Y) (B : Finset V)
    (f : Rec V → (V → Bool) → ℝ) (g : Rec V → ℝ)
    (h : ∀ X, post ν r Y X ≠ 0 → ∑ X', post ν r (Y.add X B) X' * f (Y.add X B) X' = g (Y.add X B)) :
    ∑ X, post ν r Y X * f (Y.add X B) X = ∑ X, post ν r Y X * g (Y.add X B) := by
  rw [← post_tower hν hY B f]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h0 : post ν r Y X = 0
  · simp [h0]
  · rw [h X h0]

/-- **The expected divergence does not increase when `B` is revealed.** -/
theorem kl_add_le (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y)
    (B : Finset V) :
    ∑ X, post ν r Y X * kl (post ν r (Y.add X B)) (post μ r (Y.add X B)) ≤
      kl (post ν r Y) (post μ r Y) := by
  have hYμ := good_mono hs hY
  set p := post ν r Y with hp
  set q := post μ r Y with hq
  have hpL : IsLaw p := post_isLaw hν.nonneg hY
  have hqL : IsLaw q := post_isLaw hμ.nonneg hYμ
  have hsp : ∀ X, q X = 0 → p X = 0 := post_supp hμ.nonneg hs hYμ
  set P : (V → Bool) → ℝ := fun X => ∑ Z, if agr B X Z then p Z else 0 with hP
  set Q : (V → Bool) → ℝ := fun X => ∑ Z, if agr B X Z then q Z else 0 with hQ
  -- the mean divergence as a mean of logarithms
  have h1 : ∑ X, p X * kl (post ν r (Y.add X B)) (post μ r (Y.add X B)) =
      ∑ X, p X * Real.log (post ν r (Y.add X B) X / post μ r (Y.add X B) X) :=
    post_tower hν.nonneg hY B fun Y' X' => Real.log (post ν r Y' X' / post μ r Y' X')
  have h2 : ∀ X, p X * Real.log (post ν r (Y.add X B) X / post μ r (Y.add X B) X) =
      p X * Real.log (p X / q X) - p X * Real.log (P X / Q X) := by
    intro X
    by_cases h0 : p X = 0
    · simp [h0]
    have hX := (post_ne_zero h0).2
    have hq0 : q X ≠ 0 := fun h => h0 (hsp X h)
    have hPX : 0 < P X := agr_mass_pos hν.nonneg h0 B
    have hQX : 0 < Q X := agr_mass_pos hμ.nonneg hq0 B
    rw [post_add hν.nonneg hY hX, post_add hμ.nonneg hYμ hX, ite_eq_left (agr_refl B X),
      ite_eq_left (agr_refl B X), ← mul_sub]
    congr 1
    change Real.log (p X / P X / (q X / Q X)) = _
    rw [← Real.log_div (div_ne_zero h0 hq0) (div_ne_zero hPX.ne' hQX.ne')]
    congr 1
    field_simp
  rw [h1]
  simp only [h2, Finset.sum_sub_distrib]
  change kl p q - _ ≤ _
  -- the subtracted term is a relative entropy
  set w : (V → Bool) → ℝ := fun X => p X * (Q X / P X) with hw
  have hP0 : ∀ X, 0 ≤ P X := fun X => Finset.sum_nonneg fun Z _ => by
    split_ifs <;> [exact hpL.nonneg Z; exact le_rfl]
  have hwsum : ∑ X, w X ≤ 1 := by
    have e : ∀ X, w X = ∑ Z, (if agr B Z X then p X else 0) * (q Z / P Z) := by
      intro X
      rw [hw]
      simp only [hQ, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Z _ => ?_
      by_cases h : agr B X Z
      · rw [ite_eq_left h, ite_eq_left (agr_symm.1 h)]
        rw [show P Z = P X from agr_sum_congr h p]
      · rw [ite_eq_right h, ite_eq_right fun k => h (agr_symm.1 k)]; simp
    simp only [e]
    rw [Finset.sum_comm, ← hqL.sum_eq_one]
    refine Finset.sum_le_sum fun Z _ => ?_
    rw [← Finset.sum_mul]
    change P Z * (q Z / P Z) ≤ q Z
    rcases (hP0 Z).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact hqL.nonneg Z
    · rw [mul_div_cancel₀ _ h.ne']
  have h3 : 0 ≤ ∑ X, p X * Real.log (P X / Q X) := by
    have hlog : ∀ X, p X - w X ≤ p X * Real.log (P X / Q X) := by
      intro X
      by_cases h0 : p X = 0
      · simp [hw, h0]
      have hq0 : q X ≠ 0 := fun h => h0 (hsp X h)
      have hPX : 0 < P X := agr_mass_pos hν.nonneg h0 B
      have hQX : 0 < Q X := agr_mass_pos hμ.nonneg hq0 B
      have := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos hPX hQX)) (hpL.nonneg X)
      rw [inv_div, mul_sub, mul_one] at this
      exact this
    have := Finset.sum_le_sum fun X (_ : X ∈ univ) => hlog X
    rw [Finset.sum_sub_distrib, hpL.sum_eq_one] at this
    linarith
  linarith

end Law

end CriticalMixing.HardCoreUpper.Rounds
