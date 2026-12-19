import CriticalMixing.HardCore.Upper.Interfaces
import CriticalMixing.HardCore.Upper.Influence.Scales

/-!
# The weights of the static prefixes

`prefSum` is a nonnegative linear functional, so it has weights `pw i Q ≥ 0` with
`prefSum g i = ∑ Q, pw i Q * g Q`. These are the `w_{iQ}` of Proposition 6.1. They vanish at queries
none of whose neighbours is deleted, because every prefix has at least one step.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {Ω : V → Ord V → ℝ}
  {t : ℝ}

/-- The walk operator as a linear map. -/
def uwL (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) :
    (St V → ℝ) →ₗ[ℝ] (St V → ℝ) where
  toFun := uw G d Ω ℓ
  map_add' f g := by
    funext Q
    simp only [uw, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have e : (∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then
        f (child G ρ Q u) + g (child G ρ Q u) else 0) =
        (∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then f (child G ρ Q u) else 0) +
          ∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then g (child G ρ Q u) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [e]; ring
  map_smul' c f := by
    funext Q
    simp only [uw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have e : (∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then
        c * f (child G ρ Q u) else 0) =
        c * ∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then f (child G ρ Q u) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [e]; ring

theorem uwL_pow (ℓ : V → ℝ) (n : ℕ) (g : St V → ℝ) :
    ((uwL G d Ω ℓ) ^ n) g = (uw G d Ω ℓ)^[n] g := pow_apply_eq_iterate _ _ _

/-- `prefSum` as a linear functional. -/
def prefL (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (i : V) :
    (St V → ℝ) →ₗ[ℝ] ℝ :=
  ∑ l ∈ Icc 1 (lB t), ∑ j ∈ range (JB t),
    (LinearMap.proj ((∅, i) : St V)) ∘ₗ (uwL G d Ω (fun _ => 1)) ^ (l + j * hB t)

theorem prefL_apply (i : V) (g : St V → ℝ) : prefL G d Ω t i g = prefSum G d Ω t g i := by
  simp only [prefL, prefSum, sw, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    uwL_pow]

/-- The weight of the query `Q` in the row `i`. -/
def pw (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (i : V) (Q : St V) : ℝ :=
  prefSum G d Ω t (fun Q' => if Q = Q' then 1 else 0) i

theorem prefSum_eq (g : St V → ℝ) (i : V) :
    prefSum G d Ω t g i = ∑ Q, pw G d Ω t i Q * g Q := by
  rw [← prefL_apply, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [prefL_apply, smul_eq_mul, mul_comm]
  rfl

theorem uw_nonneg (hΩ : IsOrd Ω) (ℓ : V → ℝ) {g : St V → ℝ} (hg : ∀ Q, 0 ≤ g Q) (Q : St V) :
    0 ≤ uw G d Ω ℓ g Q := by
  refine Finset.sum_nonneg fun ρ _ => mul_nonneg ((hΩ Q.2).nonneg ρ) ?_
  refine div_nonneg (Finset.sum_nonneg fun u _ => ?_) (Nat.cast_nonneg d)
  split_ifs <;> [exact hg _; exact le_rfl]

theorem uw_iterate_nonneg (hΩ : IsOrd Ω) (ℓ : V → ℝ) {g : St V → ℝ} (hg : ∀ Q, 0 ≤ g Q) (n : ℕ) :
    ∀ Q, 0 ≤ (uw G d Ω ℓ)^[n] g Q := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    intro Q
    rw [Function.iterate_succ_apply']
    exact uw_nonneg hΩ ℓ ih Q

theorem prefSum_nonneg (hΩ : IsOrd Ω) {g : St V → ℝ} (hg : ∀ Q, 0 ≤ g Q) (i : V) :
    0 ≤ prefSum G d Ω t g i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => uw_iterate_nonneg hΩ _ hg _ _

theorem pw_nonneg (hΩ : IsOrd Ω) (i : V) (Q : St V) : 0 ≤ pw G d Ω t i Q :=
  prefSum_nonneg hΩ (fun Q' => by split_ifs <;> norm_num) i

theorem nontop_child (ρ : Ord V) (Q : St V) {u : V} (hu : u ∈ G.neighborFinset Q.2) :
    Nontop G (child G ρ Q u) := by
  refine ⟨Q.2, ?_, ((G.mem_neighborFinset Q.2 u).1 hu).symm⟩
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

/-- One step only sees the queries with a deleted neighbour. -/
theorem uw_congr (ℓ : V → ℝ) {g g' : St V → ℝ} (h : ∀ Q, Nontop G Q → g Q = g' Q) :
    uw G d Ω ℓ g = uw G d Ω ℓ g' := by
  funext Q
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [h _ (nontop_child ρ Q hu)]

theorem pw_eq_zero (i : V) {Q : St V} (hQ : ¬Nontop G Q) : pw G d Ω t i Q = 0 := by
  unfold pw prefSum
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨n, hn⟩ : ∃ n, l + j * hB t = n + 1 :=
    ⟨l + j * hB t - 1, by have := (Finset.mem_Icc.1 hl).1; omega⟩
  have hz : uw G d Ω (fun _ => (1 : ℝ)) (fun Q' => if Q = Q' then 1 else 0) =
      uw G d Ω (fun _ => 1) fun _ => 0 :=
    uw_congr _ fun Q' hQ' => ite_eq_right fun h => hQ (by rw [h]; exact hQ')
  rw [hn, Function.iterate_succ_apply, sw, hz]
  have h0 : uw G d Ω (fun _ => (1 : ℝ)) (fun _ => 0) = fun _ => 0 := by
    funext Q'; simp [uw]
  rw [h0]
  have h1 : ∀ n, (uw G d Ω fun _ => (1 : ℝ))^[n] (fun _ => 0) = fun _ => 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, h0, ih]
  rw [h1]

/-- The total weight of a row. -/
theorem sum_pw_le (hSt : StaticWalkSums) (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hΩ : IsOrd Ω) (i : V) : ∑ Q, pw G d Ω t i Q ≤ lB t * JB t * aa d := by
  have h := prefSum_eq (G := G) (d := d) (Ω := Ω) (t := t) (fun _ => 1) i
  simp only [mul_one] at h
  rw [← h]
  calc prefSum G d Ω t (fun _ => 1) i ≤ ∑ _l ∈ Icc 1 (lB t), ∑ _j ∈ range (JB t), aa d :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (hSt V G d Ω hd hdeg hΩ _ i).1
    _ = _ := by simp; ring

end CriticalMixing.HardCoreUpper.Rounds
