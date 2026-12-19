import CriticalMixing.HardCore.Lower.Average
import CriticalMixing.HardCore.Lower.Term

/-!
# The average partition function as an explicit sum

By `|S| + |T| ≤ m` and the exchange of sides, the total weight is at most twice the weight of `2|S| ≤ m`. For
fixed `S` the sum over `T` factorizes into two coefficients.
-/

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

/-- A sum over subsets that only sees the sizes inside and outside `S`. -/
lemma sum_split {m : ℕ} (S : Finset (Fin m)) (a : ℝ) (f g : ℕ → ℝ) :
    ∑ T : Finset (Fin m), a ^ T.card * (f (S \ T).card * g (S ∪ T)ᶜ.card) =
      (∑ t ∈ range (S.card + 1), (S.card.choose t : ℝ) * a ^ t * f (S.card - t)) *
        ∑ t ∈ range (m - S.card + 1), ((m - S.card).choose t : ℝ) * a ^ t * g (m - S.card - t) := by
  have hSc : Sᶜ.card = m - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have e1 : ∑ t ∈ range (S.card + 1), (S.card.choose t : ℝ) * a ^ t * f (S.card - t)
      = ∑ T1 ∈ S.powerset, a ^ T1.card * f (S.card - T1.card) := by
    rw [Finset.sum_powerset_apply_card fun t => a ^ t * f (S.card - t)]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have e2 : ∑ t ∈ range (m - S.card + 1), ((m - S.card).choose t : ℝ) * a ^ t * g (m - S.card - t)
      = ∑ T2 ∈ Sᶜ.powerset, a ^ T2.card * g (m - S.card - T2.card) := by
    rw [Finset.sum_powerset_apply_card fun t => a ^ t * g (m - S.card - t), hSc]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  rw [e1, e2, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T ∩ S, T \ S)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp only [mem_product, mem_powerset]
    refine ⟨Finset.inter_subset_right, fun x hx => ?_⟩
    rw [Finset.mem_compl]; exact (Finset.mem_sdiff.mp hx).2
  · intro p _; exact mem_univ _
  · intro T _; ext x; simp
  · rintro ⟨T1, T2⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have k1 : ∀ x ∈ T1, x ∈ S := fun x hx => hp.1 hx
    have k2 : ∀ x ∈ T2, x ∉ S := fun x hx => Finset.mem_compl.mp (hp.2 hx)
    refine Prod.ext ?_ ?_
    · ext x; have := k1 x; have := k2 x; simp; tauto
    · ext x; have := k1 x; have := k2 x; simp; tauto
  · intro T _
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2
    have h3 := Finset.card_union_add_card_inter S T
    rw [Finset.inter_comm S T] at h3
    have h4 : (S ∪ T)ᶜ.card = m - (S ∪ T).card := by rw [Finset.card_compl, Fintype.card_fin]
    have e3 : (S \ T).card = S.card - (T ∩ S).card := by omega
    have e4 : (S ∪ T)ᶜ.card = m - S.card - (T \ S).card := by rw [h4]; omega
    rw [e3, e4, ← h1, pow_add]; ring

/-- A power in the weight of a fixed set `S`. -/
lemma avg_S {m d h : ℕ} (hm : m * (d + 1) = 2 * h) (S : Finset (Fin m)) (hS : 2 * S.card ≤ m) :
    ∑ T, ∑ e : Fin h × Bool ≃ Fin m × Fin (d + 1), wt (lam d) (pr e) S T =
      lam d ^ S.card * ∑ j ∈ range (S.card * (d + 1) / 2 + 1),
        (cntN h j (S.card * (d + 1) - 2 * j) : ℝ) *
          (coef d S.card (2 * j) * coef d (m - S.card) (S.card * (d + 1) - 2 * j)) := by
  have hKh : S.card * (d + 1) ≤ h := by
    have : 2 * (S.card * (d + 1)) ≤ 2 * h := by
      rw [← hm]
      calc 2 * (S.card * (d + 1)) = (2 * S.card) * (d + 1) := by ring
        _ ≤ m * (d + 1) := Nat.mul_le_mul_right _ hS
    omega
  rw [Finset.sum_congr rfl fun T _ => avg_fixed hm (lam d) S T hKh]
  have e1 : ∀ T : Finset (Fin m), lam d ^ (S.card + T.card) *
      ∑ j ∈ range (S.card * (d + 1) / 2 + 1), (cntN h j (S.card * (d + 1) - 2 * j) : ℝ) *
          ((((S \ T).card * (d + 1)).choose (2 * j) : ℝ) *
            (((S ∪ T)ᶜ.card * (d + 1)).choose (S.card * (d + 1) - 2 * j) : ℝ))
      = ∑ j ∈ range (S.card * (d + 1) / 2 + 1),
          lam d ^ S.card * ((cntN h j (S.card * (d + 1) - 2 * j) : ℝ) * (lam d ^ T.card *
          ((((S \ T).card * (d + 1)).choose (2 * j) : ℝ) *
            (((S ∪ T)ᶜ.card * (d + 1)).choose (S.card * (d + 1) - 2 * j) : ℝ)))) := by
    intro T
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [Finset.sum_congr rfl fun T _ => e1 T, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [sum_split S (lam d) (fun n => ((n * (d + 1)).choose (2 * j) : ℝ))
    (fun n => ((n * (d + 1)).choose (S.card * (d + 1) - 2 * j) : ℝ))]
  unfold coef
  congr 1 <;> exact Finset.sum_congr rfl fun t _ => by rw [mul_comm (d + 1)]

/-- The total weight is at most twice the part with `2|S| ≤ m`. -/
lemma half_bound {m D : ℕ} (hD : 0 < D) {a : ℝ} (ha : 0 < a) {om : Equiv.Perm (Fin m × Fin D)}
    (h : Function.Involutive om) :
    ∑ S, ∑ T, wt a om S T ≤
      2 * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m), ∑ T, wt a om S T := by
  have hwt : ∀ S T, 0 ≤ wt a om S T := fun S T => by unfold wt; split_ifs <;> positivity
  have h1 : ∀ S T : Finset (Fin m), wt a om S T ≤
      (if 2 * S.card ≤ m then wt a om S T else 0) + (if 2 * T.card ≤ m then wt a om S T else 0) := by
    intro S T
    by_cases hc : Compat om S T
    · have := hc.card_le hD
      have h0 := hwt S T
      by_cases h2 : 2 * S.card ≤ m
      · rw [ite_eq_left h2]; split_ifs <;> linarith
      · rw [ite_eq_right h2, ite_eq_left (by omega)]; linarith
    · have : wt a om S T = 0 := ite_eq_right hc
      rw [this]; simp
  have h2 : ∑ S, ∑ T, (if 2 * S.card ≤ m then wt a om S T else 0)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m), ∑ T, wt a om S T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  have h3 : ∑ S, ∑ T, (if 2 * T.card ≤ m then wt a om S T else 0)
      = ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m), ∑ T, wt a om S T := by
    rw [Finset.sum_comm, ← h2]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by rw [wt_comm a h T S]
  calc ∑ S, ∑ T, wt a om S T
      ≤ ∑ S, ∑ T, ((if 2 * S.card ≤ m then wt a om S T else 0) +
          (if 2 * T.card ≤ m then wt a om S T else 0)) :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => h1 S T
    _ = _ := by simp only [Finset.sum_add_distrib]; rw [h2, h3]; ring

/-- The crude bound for a fixed set `S`. -/
lemma wt_sum_le {m D : ℕ} {a : ℝ} (ha : 0 < a) (om : Equiv.Perm (Fin m × Fin D))
    (S : Finset (Fin m)) : ∑ T, wt a om S T ≤ a ^ S.card * (1 + a) ^ m := by
  have h1 : ∑ T : Finset (Fin m), a ^ T.card = (1 + a) ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow a 1 (univ : Finset (Fin m))
    simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this, add_comm]
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  unfold wt
  split_ifs
  · rw [pow_add]
  · positivity

end CriticalMixing.HCLower
