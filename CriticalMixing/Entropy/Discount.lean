import CriticalMixing.Entropy.Survival
import CriticalMixing.HardCore.Upper.Influence.Subcritical
import CriticalMixing.HardCore.Upper.Recursion.Weitz
import CriticalMixing.HardCore.Upper.Recursion.Squared

/-!
# Derivative mass just above the critical activity

Decrease the parent activity alone, keeping every child probability fixed.
Squared contraction then loses at most the factor by which the parent
activity was decreased.
-/

noncomputable section
open Finset
open scoped Classical
namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → ℝ}
  {d : ℕ} {b : ℝ} {Q : St V} {Ω : V → Ord V → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma par_scale {l : ℝ} {s : Finset V} {q : V → ℝ} (hl : 0 ≤ l)
    (h : ∀ i ∈ s, q i ≤ 1) (hb : 1 ≤ b) :
    par l s q ≤ b * par (l / b) s q := by
  have hp : 0 ≤ ∏ i ∈ s, (1 - q i) := prod_nonneg fun i hi => sub_nonneg.mpr (h i hi)
  have hb0 : 0 < b := by linarith
  rw [par, par, ← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hb0.ne']
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (div_le_self hl hb) hp) _

lemma sum_Kc_scaled (hS : Sys G d ℓ b) (hb : 1 ≤ b) (hb' : b ≤ Real.exp 1)
    (hQ : Nontop G Q) (ρ : Ord V) :
    ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) ^ 2 ≤ b / d := by
  obtain ⟨c, hc, h⟩ := squaredContraction
  let l := cut ℓ Q.1 Q.2
  let q := fun u => pr G ℓ (child G ρ Q u)
  have hd := hS.two_le
  have hb0 : 0 < b := by linarith
  have hl : 0 ≤ l := cut_nonneg hS.nonneg _ _
  have hl' : l / b ≤ lamC d := by
    rw [div_le_iff₀ hb0, mul_comm]
    exact (cut_le hS.nonneg _ _).trans (hS.le _)
  have hq : ∀ i ∈ slots G Q, 0 ≤ q i ∧ q i ≤ qMax d :=
    fun i _ => ⟨pr_nonneg hS.nonneg _,
      Recursion.pr_le_qMax (G := G) hS.nonneg (fun u => (hS.le u).trans
        (mul_le_mul_of_nonneg_right hb' (lamC_pos hd).le)) _⟩
  have hsum : 0 ≤ ∑ i ∈ slots G Q, q i := Finset.sum_nonneg fun i hi => (hq _ hi).1
  have h1 := (h d hd V (slots G Q) (card_slots_nontop hS.degree_le hQ)
    (l/b) q (div_nonneg hl hb0.le) hl' hq).1
  have h2 : (l / b) / lamC d ≤ 1 := (div_le_one (lamC_pos hd)).mpr hl'
  have h3 : (d : ℝ) * par (l / b) (slots G Q) q * ∑ u ∈ slots G Q, q u ≤ 1 := by
    have h4 := mul_nonneg hc.le (add_nonneg
      (sq_nonneg ((d : ℝ) * par (l/b) (slots G Q) q - 1)) (sub_nonneg.mpr h2))
    linarith
  have h5 : pr G ℓ Q ≤ b * par (l/b) (slots G Q) q := by
    rw [pr_eq_par weitzRecursion hS.nonneg ρ Q]
    exact par_scale hl (fun _ _ => pr_le_one hS.nonneg _) hb
  rw [sum_Kc_sq hS.nonneg, le_div_iff₀ (by positivity)]
  calc _ ≤ b * par (l/b) (slots G Q) q * (∑ u ∈ slots G Q, q u) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hsum) (Nat.cast_nonneg _)
    _ = b * (d * par (l/b) (slots G Q) q * ∑ u ∈ slots G Q, q u) := by ring
    _ ≤ b := mul_le_of_le_one_right hb0.le h3

lemma square_scaled (hS : Sys G d ℓ b) (hb : 1 ≤ b) (hb' : b ≤ Real.exp 1)
    (hQ : Nontop G Q) (ρ : Ord V) (f : V → ℝ) :
    (∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) * f u) ^ 2 ≤
      b * ((∑ u ∈ slots G Q, f u ^ 2) / d) := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq (slots G Q)
    (fun u => Kc G ℓ Q (child G ρ Q u)) f).trans ?_
  refine (mul_le_mul_of_nonneg_right (sum_Kc_scaled hS hb hb' hQ ρ)
    (Finset.sum_nonneg fun u _ => sq_nonneg (f u))).trans_eq ?_
  ring

lemma Z_sq_scaled (hS : Sys G d ℓ b) (hb : 1 ≤ b) (hb' : b ≤ Real.exp 1) (hΩ : IsOrd Ω) :
    ∀ (j : ℕ) (Q : St V), Nontop G Q →
      Z G Ω ℓ j Q ^ 2 ≤ b ^ j * (uw G d Ω ℓ)^[j] (fun _ => 1) Q
  | 0, Q, _ => by
    rw [Z, Zg, Function.iterate_zero, id_eq]
    split_ifs <;> norm_num
  | j + 1, Q, hQ => by
    have hb0 : 0 < b := by linarith
    rw [Z, Zg_succ_slots, Function.iterate_succ_apply', pow_succ' b j, mul_assoc b]
    refine (ord_sum_sq_le hΩ _ _).trans ?_
    conv_rhs =>
      unfold uw
      rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [mul_left_comm (b^j), mul_left_comm b (Ω Q.2 ρ)]
    refine mul_le_mul_of_nonneg_left ?_ ((hΩ _).nonneg _)
    rw [sum_slots Q _ fun u hu => ite_eq_right (child_dead hu)]
    refine (square_scaled hS hb hb' hQ ρ _).trans (mul_le_mul_of_nonneg_left ?_ hb0.le)
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (Nat.cast_nonneg d)
    split_ifs with hl
    · exact Z_sq_scaled hS hb hb' hΩ j _ (child_nontop (Finset.mem_filter.1 hu).1)
    · rw [Zg_dead hl, zero_pow two_ne_zero, mul_zero]

end CriticalMixing.HardCoreUpper
