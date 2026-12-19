import CriticalMixing.HardCore.Upper.Influence.Subcritical
import CriticalMixing.HardCore.Upper.Influence.Scales

/-!
# Proposition 6.1, sections 5 to 7 of the blueprint: the first few levels

* `capQ Q = max 1 (d p)` and `qQ Q = p / capQ Q = min p (1 / d)`; the capped quantity is `capQ * Φ`.
* `TT f Q = 𝔼_ρ ∑_u capQ Q * qQ Q_u * f Q_u`, with `TT 1 ≤ 1` at nontop queries (`TT_le`) and a gain at
  queries with `d p > 1 + δ` (`TT_high_le`).
* `RR n`: the mass still running after `n` steps when the walk stops at `|d p - 1| ≤ δ`; `RR_le` is the
  decay over pairs of steps.
* `capped_expand`: the expansion up to the first stop.
* `telescope_TT`, `top_exc_le`: the total coefficient of a set of queries at depth `j + 1` from the top is at
  most `8 √(static mass)`, with no constant raised to the power `j`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : V → ℝ} {d : ℕ}
  {Ω : V → Ord V → ℝ} {c δ : ℝ}

/-! ## The capped quantity -/

/-- `max (1, d p)`. -/
def capQ (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (Q : St V) : ℝ := max 1 (d * pr G ℓ Q)

/-- `min (p, 1 / d)`, written as `p / max (1, d p)`. -/
def qQ (G : SimpleGraph V) (d : ℕ) (ℓ : V → ℝ) (Q : St V) : ℝ := pr G ℓ Q / capQ G d ℓ Q

theorem one_le_capQ (Q : St V) : 1 ≤ capQ G d ℓ Q := le_max_left _ _

theorem capQ_pos (Q : St V) : 0 < capQ G d ℓ Q := one_pos.trans_le (one_le_capQ Q)

theorem capQ_le (hW : WeitzRecursion) (hS : Sys G d ℓ 1) (Q : St V) : capQ G d ℓ Q ≤ 16 :=
  max_le (by norm_num) (d_mul_pr_le hW hS Q)

theorem qQ_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : 0 ≤ qQ G d ℓ Q :=
  div_nonneg (pr_nonneg hℓ Q) (capQ_pos Q).le

theorem qQ_mul_capQ (Q : St V) : qQ G d ℓ Q * capQ G d ℓ Q = pr G ℓ Q :=
  div_mul_cancel₀ _ (capQ_pos Q).ne'

theorem qQ_le_pr (hℓ : ∀ v, 0 ≤ ℓ v) (Q : St V) : qQ G d ℓ Q ≤ pr G ℓ Q :=
  div_le_self (pr_nonneg hℓ Q) (one_le_capQ Q)

theorem qQ_le (hd : 0 < d) (Q : St V) : qQ G d ℓ Q ≤ 1 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [qQ, div_le_div_iff₀ (capQ_pos Q) hd', one_mul, mul_comm]
  exact le_max_right _ _

theorem qQ_dead {Q : St V} (h : ¬Live ℓ Q) : qQ G d ℓ Q = 0 := by rw [qQ, pr_dead h, zero_div]

/-! ## The operator of the capped recursion -/

/-- One step of the capped recursion. -/
def TT (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) (f : St V → ℝ) (Q : St V) : ℝ :=
  ∑ ρ, Ω Q.2 ρ * ∑ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) * f (child G ρ Q u)

theorem TT_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (hΩ : IsOrd Ω) {f : St V → ℝ} (hf : ∀ Q, 0 ≤ f Q) (Q : St V) :
    0 ≤ TT G d Ω ℓ f Q :=
  ord_sum_nonneg hΩ _ fun _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (capQ_pos _).le (qQ_nonneg hℓ _)) (hf _)

theorem TT_iter_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (hΩ : IsOrd Ω) {f : St V → ℝ} (hf : ∀ Q, 0 ≤ f Q) :
    ∀ j Q, 0 ≤ (TT G d Ω ℓ)^[j] f Q
  | 0, Q => hf Q
  | j + 1, Q => by
    rw [Function.iterate_succ_apply']
    exact TT_nonneg hℓ hΩ (TT_iter_nonneg hℓ hΩ hf j) Q

theorem TT_mono (hℓ : ∀ v, 0 ≤ ℓ v) (hΩ : IsOrd Ω) {f g : St V → ℝ}
    (h : ∀ Q, Nontop G Q → f Q ≤ g Q) (Q : St V) : TT G d Ω ℓ f Q ≤ TT G d Ω ℓ g Q :=
  ord_sum_mono hΩ _ fun _ => Finset.sum_le_sum fun _ hu =>
    mul_le_mul_of_nonneg_left (h _ (child_nontop (Finset.mem_filter.1 hu).1))
      (mul_nonneg (capQ_pos _).le (qQ_nonneg hℓ _))

theorem TT_lin (f g : St V → ℝ) (x y : ℝ) (Q : St V) :
    TT G d Ω ℓ (fun Q => x * f Q + y * g Q) Q = x * TT G d Ω ℓ f Q + y * TT G d Ω ℓ g Q := by
  simp only [TT, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun u _ => by ring

theorem TT_sum {ι : Type} (s : Finset ι) (f : ι → St V → ℝ) (Q : St V) :
    TT G d Ω ℓ (fun Q => ∑ i ∈ s, f i Q) Q = ∑ i ∈ s, TT G d Ω ℓ (f i) Q := by
  simp only [TT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.mul_sum]

section Mass

variable (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
  (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q)

include hc hS hΩ hF

/-- The row sums of the capped recursion are at most one. -/
theorem cap_row_le (ρ : Ord V) {Q : St V} (hQ : Nontop G Q) :
    ∑ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) ≤ 1 := by
  have hd : 0 < d := by have := hS.two_le; omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases le_total (d * pr G ℓ Q) 1 with h | h
  · rw [capQ, max_eq_left h]
    calc _ ≤ ∑ _u ∈ slots G Q, (1 / d : ℝ) :=
          Finset.sum_le_sum fun u _ => by rw [one_mul]; exact qQ_le hd _
      _ = (slots G Q).card / d := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by
          rw [div_le_one hd']
          exact_mod_cast card_slots_nontop hS.degree_le hQ
  · rw [capQ, max_eq_right h, ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ =>
      qQ_le_pr hS.nonneg _) (by linarith)) ((hF ρ Q hQ).sum_pr_le hc hS)

theorem TT_le {f : St V → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ Q, Nontop G Q → f Q ≤ M) {Q : St V}
    (hQ : Nontop G Q) : TT G d Ω ℓ f Q ≤ M := by
  refine ord_sum_le hΩ _ fun ρ => ?_
  calc _ ≤ ∑ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) * M :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (hf _ (child_nontop (Finset.mem_filter.1 hu).1))
          (mul_nonneg (capQ_pos _).le (qQ_nonneg hS.nonneg _))
    _ ≤ 1 * M := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (cap_row_le hc hS hΩ hF ρ hQ) hM
    _ = M := one_mul M

/-- The gain at a query with `d p > 1 + δ`. -/
theorem TT_high_le (hδ : 0 ≤ δ) {f : St V → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ Q, Nontop G Q → f Q ≤ M) {Q : St V} (hQ : Nontop G Q) (hp : 1 + δ < d * pr G ℓ Q) :
    TT G d Ω ℓ f Q ≤ (1 - c * δ ^ 2) * M := by
  refine ord_sum_le hΩ _ fun ρ => ?_
  have h1 : ∑ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) ≤ 1 - c * δ ^ 2 := by
    rw [capQ, max_eq_right (by linarith), ← Finset.mul_sum]
    have h2 := (hF ρ Q hQ).deficit
    have h4 : ℓ Q.2 / lamC d ≤ 1 := (div_le_one (lamC_pos hS.two_le)).2 (hS.le_lamC _)
    have h5 : c * δ ^ 2 ≤ c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc
    have h6 : d * pr G ℓ Q * ∑ u ∈ slots G Q, qQ G d ℓ (child G ρ Q u) ≤
        d * pr G ℓ Q * ∑ u ∈ slots G Q, pr G ℓ (child G ρ Q u) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => qQ_le_pr hS.nonneg _) (by linarith)
    linarith
  calc _ ≤ ∑ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) * M :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (hf _ (child_nontop (Finset.mem_filter.1 hu).1))
          (mul_nonneg (capQ_pos _).le (qQ_nonneg hS.nonneg _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h1 hM

end Mass

/-! ## Stopping at the first query with `|d p - 1| ≤ δ` -/

/-- The mass still running after `n` steps. -/
def RR (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) (δ : ℝ) : ℕ → St V → ℝ
  | 0, _ => 1
  | n + 1, Q => if |d * pr G ℓ Q - 1| ≤ δ then 0 else TT G d Ω ℓ (RR G d Ω ℓ δ n) Q

theorem RR_nonneg (hℓ : ∀ v, 0 ≤ ℓ v) (hΩ : IsOrd Ω) : ∀ n Q, 0 ≤ RR G d Ω ℓ δ n Q
  | 0, _ => zero_le_one
  | n + 1, Q => by
    rw [RR]; split_ifs
    · exact le_rfl
    · exact TT_nonneg hℓ hΩ (RR_nonneg hℓ hΩ n) Q

section Stop

variable (hc : 0 ≤ c) (hc1 : c ≤ 1) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
  (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q)

include hc hc1 hS hΩ hF

/-- (6.2) of the blueprint: every two steps that continue lose a factor `1 - c δ²`. -/
theorem RR_le (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : ∀ (s : ℕ) (Q : St V), Nontop G Q →
    RR G d Ω ℓ δ (2 * s) Q ≤ (1 - c * δ ^ 2) ^ s
  | 0, _, _ => by simp [RR]
  | s + 1, Q, hQ => by
    have hd : 0 < d := by have := hS.two_le; omega
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hcδ : c * δ ^ 2 ≤ δ := by
      calc c * δ ^ 2 ≤ 1 * δ ^ 2 := by gcongr
        _ ≤ δ := by nlinarith
    have hθ : 0 ≤ 1 - c * δ ^ 2 := by linarith
    set M : ℝ := (1 - c * δ ^ 2) ^ s with hMdef
    have hM : 0 ≤ M := pow_nonneg hθ s
    have ih : ∀ Q', Nontop G Q' → RR G d Ω ℓ δ (2 * s) Q' ≤ M := RR_le hδ hδ1 s
    have h1 : ∀ Q', Nontop G Q' → RR G d Ω ℓ δ (2 * s + 1) Q' ≤ M := by
      intro Q' hQ'
      rw [RR]; split_ifs
      · exact hM
      · exact TT_le hc hS hΩ hF hM ih hQ'
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, RR, pow_succ, mul_comm _ (1 - c * δ ^ 2)]
    split_ifs with hstop
    · exact mul_nonneg hθ hM
    rw [abs_le, not_and_or, not_le, not_le] at hstop
    rcases hstop with hlow | hhigh
    · -- a low query: the cap is inactive, and every child loses a factor
      refine ord_sum_le hΩ _ fun ρ => ?_
      have hcap : capQ G d ℓ Q = 1 := by rw [capQ, max_eq_left (by linarith)]
      have h2 : ∀ u ∈ slots G Q, capQ G d ℓ Q * qQ G d ℓ (child G ρ Q u) *
          RR G d Ω ℓ δ (2 * s + 1) (child G ρ Q u) ≤ (1 - c * δ ^ 2) * M / d := by
        intro u hu
        have hu' : Nontop G (child G ρ Q u) := child_nontop (Finset.mem_filter.1 hu).1
        have hq0 := qQ_nonneg (G := G) (d := d) hS.nonneg (child G ρ Q u)
        rw [hcap, one_mul]
        by_cases h3 : |d * pr G ℓ (child G ρ Q u) - 1| ≤ δ
        · rw [RR, ite_eq_left h3, mul_zero]
          exact div_nonneg (mul_nonneg hθ hM) hd'.le
        · have h4 := h3
          rw [abs_le, not_and_or, not_le, not_le] at h4
          rcases h4 with h4 | h4
          · have h5 : qQ G d ℓ (child G ρ Q u) ≤ (1 - c * δ ^ 2) / d := by
              refine (qQ_le_pr hS.nonneg _).trans ?_
              rw [le_div_iff₀ hd', mul_comm]
              linarith
            calc _ ≤ (1 - c * δ ^ 2) / d * M := mul_le_mul h5 (h1 _ hu')
                  (RR_nonneg hS.nonneg hΩ _ _) (by positivity)
              _ = _ := by ring
          · have h5 : RR G d Ω ℓ δ (2 * s + 1) (child G ρ Q u) ≤ (1 - c * δ ^ 2) * M := by
              rw [RR, ite_eq_right h3]
              exact TT_high_le hc hS hΩ hF hδ hM ih hu' (by linarith)
            calc _ ≤ 1 / d * ((1 - c * δ ^ 2) * M) := mul_le_mul (qQ_le hd _) h5
                  (RR_nonneg hS.nonneg hΩ _ _) (by positivity)
              _ = _ := by ring
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hd', mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast card_slots_nontop hS.degree_le hQ) (mul_nonneg hθ hM)
    · exact TT_high_le hc hS hΩ hF hδ hM h1 hQ (by linarith)

/-- (6.4) of the blueprint. Here `E` marks the queries where only the rough bound `Γ` is available. -/
theorem capped_expand (hW : WeitzRecursion) {τ β Γ : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    (E : St V → ℝ) (hE0 : ∀ Q, 0 ≤ E Q)
    (hrough : ∀ Q k, τ * (capQ G d ℓ Q * Phi G Ω ℓ k Q) ≤ Γ)
    (hgood : ∀ Q k, Nontop G Q → |d * pr G ℓ Q - 1| ≤ δ →
      τ * (capQ G d ℓ Q * Phi G Ω ℓ k Q) ≤ β + Γ * E Q) :
    ∀ (n : ℕ) (Q : St V) (k : ℕ), Nontop G Q → τ * (capQ G d ℓ Q * Phi G Ω ℓ k Q) ≤
      β + 16 * τ * (n + 1) +
        Γ * (RR G d Ω ℓ δ n Q + ∑ j ∈ range (n + 1), (TT G d Ω ℓ)^[j] E Q)
  | 0, Q, k, _ => by
    have h1 := hrough Q k
    have h2 := mul_nonneg hΓ (hE0 Q)
    simp only [RR, Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      Function.iterate_zero, id_eq, mul_add, mul_one]
    linarith
  | n + 1, Q, k, hQ => by
    have hiter : ∀ j Q', 0 ≤ (TT G d Ω ℓ)^[j] E Q' := TT_iter_nonneg hS.nonneg hΩ hE0
    have hR := RR_nonneg (G := G) (d := d) (δ := δ) hS.nonneg hΩ
    have hpos : 0 ≤ β + 16 * τ * ((n + 1 : ℕ) + 1) + Γ * (RR G d Ω ℓ δ (n + 1) Q +
        ∑ j ∈ range (n + 1 + 1), (TT G d Ω ℓ)^[j] E Q) := by
      have := mul_nonneg hΓ (add_nonneg (hR (n + 1) Q)
        (Finset.sum_nonneg fun j (_ : j ∈ range (n + 1 + 1)) => hiter j Q))
      positivity
    by_cases hstop : |d * pr G ℓ Q - 1| ≤ δ
    · have h1 := hgood Q k hQ hstop
      have h2 : E Q ≤ ∑ j ∈ range (n + 1 + 1), (TT G d Ω ℓ)^[j] E Q :=
        Finset.single_le_sum (f := fun j => (TT G d Ω ℓ)^[j] E Q) (fun j _ => hiter j Q)
          (Finset.mem_range.2 (Nat.succ_pos _))
      have h3 := mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_left (hR (n + 1) Q))) hΓ
      have h4 : 0 ≤ 16 * τ * (((n + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    cases k with
    | zero => simpa only [Phi, mul_zero] using hpos
    | succ k =>
    by_cases hl : Live ℓ Q
    swap
    · rw [Phi, ite_eq_right hl, mul_zero, mul_zero]; exact hpos
    -- one step of the capped recursion
    have hexp : capQ G d ℓ Q * Phi G Ω ℓ (k + 1) Q = capQ G d ℓ Q +
        TT G d Ω ℓ (fun Q' => capQ G d ℓ Q' * Phi G Ω ℓ k Q') Q := by
      rw [Phi_succ_slots k hl, mul_add, mul_one, TT, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← qQ_mul_capQ (d := d) (child G ρ Q u)]; ring
    set S : St V → ℝ := fun Q' => RR G d Ω ℓ δ n Q' + ∑ j ∈ range (n + 1), (TT G d Ω ℓ)^[j] E Q'
      with hSdef
    have hstep : τ * TT G d Ω ℓ (fun Q' => capQ G d ℓ Q' * Phi G Ω ℓ k Q') Q ≤
        (β + 16 * τ * (n + 1)) + Γ * TT G d Ω ℓ S Q := by
      have e1 := TT_lin (G := G) (d := d) (Ω := Ω) (ℓ := ℓ)
        (fun Q' => capQ G d ℓ Q' * Phi G Ω ℓ k Q') (fun _ => 0) τ 0 Q
      have e2 := TT_lin (G := G) (d := d) (Ω := Ω) (ℓ := ℓ) (fun _ => 1) S
        (β + 16 * τ * (n + 1)) Γ Q
      have h1 := TT_mono (d := d) hS.nonneg hΩ
        (f := fun Q' => τ * (capQ G d ℓ Q' * Phi G Ω ℓ k Q') + 0 * 0)
        (g := fun Q' => (β + 16 * τ * (n + 1)) * 1 + Γ * S Q')
        (fun Q' hQ' => by
          have := capped_expand hW hτ hβ hΓ E hE0 hrough hgood n Q' k hQ'
          simpa only [hSdef, zero_mul, add_zero, mul_one] using this) Q
      rw [e1, e2] at h1
      have h2 := TT_le hc hS hΩ hF zero_le_one (f := fun _ => (1 : ℝ)) (fun _ _ => le_rfl) hQ
      have h3 : (β + 16 * τ * (n + 1)) * TT G d Ω ℓ (fun _ => 1) Q ≤
          (β + 16 * τ * (n + 1)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hTS : TT G d Ω ℓ S Q ≤ RR G d Ω ℓ δ (n + 1) Q +
        ∑ j ∈ range (n + 1 + 1), (TT G d Ω ℓ)^[j] E Q := by
      have e1 := TT_lin (G := G) (d := d) (Ω := Ω) (ℓ := ℓ) (RR G d Ω ℓ δ n)
        (fun Q' => ∑ j ∈ range (n + 1), (TT G d Ω ℓ)^[j] E Q') 1 1 Q
      simp only [one_mul] at e1
      rw [hSdef, e1, TT_sum, RR, ite_eq_right hstop, Finset.sum_range_succ' _ (n + 1)]
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      linarith [hE0 Q]
    have h5 := mul_le_mul_of_nonneg_left hTS hΓ
    have h6 := mul_le_mul_of_nonneg_left (capQ_le hW hS Q) hτ
    rw [hexp, mul_add]
    push_cast
    linarith

end Stop

/-! ## The telescoping coefficient -/

/-- (7.1) of the blueprint. -/
theorem telescope_TT (hℓ : ∀ v, 0 ≤ ℓ v) (f : St V → ℝ) : ∀ (j : ℕ) (Q : St V),
    √(pr G ℓ Q) / capQ G d ℓ Q * (TT G d Ω ℓ)^[j] f Q =
      Zg G Ω ℓ (fun Q => √(pr G ℓ Q) / capQ G d ℓ Q * f Q) j Q
  | 0, Q => by
    rw [Function.iterate_zero, id_eq, Zg]
    split_ifs with hl
    · rfl
    · rw [pr_dead hl, Real.sqrt_zero, zero_div, zero_mul]
  | j + 1, Q => by
    rw [Function.iterate_succ_apply', Zg_succ_slots, TT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← telescope_TT hℓ f j, Kc, Real.sqrt_mul (pr_nonneg hℓ Q), qQ]
    have h1 := (capQ_pos (G := G) (d := d) (ℓ := ℓ) Q).ne'
    have h2 := Real.mul_self_sqrt (pr_nonneg (G := G) hℓ (child G ρ Q u))
    have h3 : √(pr G ℓ Q) / capQ G d ℓ Q * (capQ G d ℓ Q *
        (pr G ℓ (child G ρ Q u) / capQ G d ℓ (child G ρ Q u)) *
          (TT G d Ω ℓ)^[j] f (child G ρ Q u)) =
        √(pr G ℓ Q) * (TT G d Ω ℓ)^[j] f (child G ρ Q u) / capQ G d ℓ (child G ρ Q u) *
          pr G ℓ (child G ρ Q u) := by
      field_simp
    rw [h3]
    linear_combination (-(√(pr G ℓ Q) * (TT G d Ω ℓ)^[j] f (child G ρ Q u) /
      capQ G d ℓ (child G ρ Q u))) * h2

/-- (7.2) of the blueprint. -/
theorem qQ_mul_iter_le (hW : WeitzRecursion) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω) {f : St V → ℝ}
    (hf : ∀ Q, 0 ≤ f Q) (j : ℕ) {Q : St V} (hQ : Nontop G Q) :
    qQ G d ℓ Q * (TT G d Ω ℓ)^[j] f Q ≤ 4 / d * Zg G Ω ℓ f j Q := by
  have hd : (0 : ℝ) < d := by have := hS.two_le; positivity
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd
  have h1 : ∀ Q', √(pr G ℓ Q') / capQ G d ℓ Q' ≤ 1 / √(d : ℝ) := by
    intro Q'
    rw [div_le_div_iff₀ (capQ_pos _) hsd, one_mul, mul_comm, ← Real.sqrt_mul hd.le]
    change xQ G d ℓ Q' ≤ _
    have h2 := xQ_sq (d := d) (G := G) hS.nonneg Q'
    rw [capQ, ← h2]
    rcases le_total (xQ G d ℓ Q') 1 with h3 | h3
    · exact h3.trans (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  have h2 : √(pr G ℓ Q) ≤ 4 / √(d : ℝ) := by
    rw [le_div_iff₀ hsd, mul_comm, ← Real.sqrt_mul hd.le]
    exact xQ_le hW hS Q
  have h3 : Zg G Ω ℓ (fun Q => √(pr G ℓ Q) / capQ G d ℓ Q * f Q) j Q ≤
      1 / √(d : ℝ) * Zg G Ω ℓ f j Q := by
    rw [← Zg_smul]
    exact Zg_mono hΩ (fun Q' _ _ => mul_le_mul_of_nonneg_right (h1 Q') (hf Q')) j Q hQ
  have h4 := Zg_nonneg (G := G) (ℓ := ℓ) hΩ hf j Q
  calc qQ G d ℓ Q * (TT G d Ω ℓ)^[j] f Q
      = √(pr G ℓ Q) * (√(pr G ℓ Q) / capQ G d ℓ Q * (TT G d Ω ℓ)^[j] f Q) := by
        rw [qQ]
        nth_rewrite 1 [← Real.mul_self_sqrt (pr_nonneg (G := G) hS.nonneg Q)]
        ring
    _ ≤ 4 / √(d : ℝ) * (1 / √(d : ℝ) * Zg G Ω ℓ f j Q) := by
        rw [telescope_TT hS.nonneg]
        refine mul_le_mul h2 h3 ?_ (by positivity)
        exact Zg_nonneg hΩ (fun Q' => mul_nonneg
          (div_nonneg (Real.sqrt_nonneg _) (capQ_pos _).le) (hf Q')) j Q
    _ = 4 / d * Zg G Ω ℓ f j Q := by
        have := Real.mul_self_sqrt hd.le
        rw [← mul_assoc, div_mul_div_comm, this, mul_one]

/-- (7.3) of the blueprint: the total coefficient from the top of a set of queries at depth `j + 1`. -/
theorem top_coeff_le (hW : WeitzRecursion) (hc : 0 ≤ c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {f : St V → ℝ} (hf : ∀ Q, 0 ≤ f Q)
    (hf2 : ∀ Q, f Q ^ 2 = f Q) (j : ℕ) (Q : St V) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : (sw G d Ω)^[j + 1] f Q ≤ ε ^ 2) :
    ∑ ρ, Ω Q.2 ρ * ∑ u ∈ slots G Q, qQ G d ℓ (child G ρ Q u) *
      (TT G d Ω ℓ)^[j] f (child G ρ Q u) ≤ 8 * ε := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hS.two_le
  have hd : (0 : ℝ) < d := by linarith
  set b : Ord V → V → ℝ := fun ρ u => Zg G Ω ℓ f j (child G ρ Q u) with hb
  have hb0 : ∀ ρ u, 0 ≤ b ρ u := fun ρ u => Zg_nonneg hΩ hf _ _
  set X : ℝ := ∑ ρ, Ω Q.2 ρ * ((∑ u ∈ slots G Q, b ρ u) / d) with hX
  have hX0 : 0 ≤ X := ord_sum_nonneg hΩ _ fun ρ =>
    div_nonneg (Finset.sum_nonneg fun u _ => hb0 ρ u) hd.le
  -- Cauchy-Schwarz over the slots and the order
  have h1 : X ^ 2 ≤ 2 * ε ^ 2 := by
    have h2 : ∀ ρ, ((∑ u ∈ slots G Q, b ρ u) / d) ^ 2 ≤
        2 * ((∑ u ∈ G.neighborFinset Q.2, if Live ℓ (child G ρ Q u) then
          (uw G d Ω ℓ)^[j] f (child G ρ Q u) else 0) / d) := by
      intro ρ
      rw [sum_slots Q _ fun u hu => ite_eq_right (child_dead hu)]
      have h3 : ∑ u ∈ slots G Q, b ρ u ^ 2 ≤ ∑ u ∈ slots G Q, if Live ℓ (child G ρ Q u) then
          (uw G d Ω ℓ)^[j] f (child G ρ Q u) else 0 := by
        refine Finset.sum_le_sum fun u hu => ?_
        split_ifs with hl
        · have := Zg_sq_le hc hS hΩ hF f j _
            (child_nontop (ρ := ρ) (Finset.mem_filter.1 hu).1)
          simpa only [hf2] using this
        · rw [hb]; simp only [Zg_dead hl]; norm_num
      have h4 : (∑ u ∈ slots G Q, b ρ u) ^ 2 ≤
          ((slots G Q).card : ℝ) * ∑ u ∈ slots G Q, b ρ u ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (slots G Q) (fun _ => (1 : ℝ)) (b ρ)
      have h5 : ((slots G Q).card : ℝ) ≤ 2 * d := by
        have : ((slots G Q).card : ℝ) ≤ d + 1 := by exact_mod_cast card_slots_le hS.degree_le Q
        linarith
      have h6 : 0 ≤ ∑ u ∈ slots G Q, b ρ u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc (∑ u ∈ slots G Q, b ρ u) ^ 2 ≤ 2 * d * ∑ u ∈ slots G Q, b ρ u ^ 2 :=
            h4.trans (mul_le_mul_of_nonneg_right h5 h6)
        _ ≤ 2 * d * ∑ u ∈ slots G Q, if Live ℓ (child G ρ Q u) then
              (uw G d Ω ℓ)^[j] f (child G ρ Q u) else 0 := by gcongr
        _ = _ := by field_simp
    calc X ^ 2 ≤ ∑ ρ, Ω Q.2 ρ * ((∑ u ∈ slots G Q, b ρ u) / d) ^ 2 := ord_sum_sq_le hΩ _ _
      _ ≤ _ := ord_sum_mono hΩ _ h2
      _ = 2 * (uw G d Ω ℓ)^[j + 1] f Q := by
          rw [Function.iterate_succ_apply', uw, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ _ => by ring
      _ ≤ 2 * ε ^ 2 := by
          have := (uw_iter_le_sw (ℓ := ℓ) (d := d) (G := G) hΩ hf (j + 1) Q).trans hm
          linarith
  have h2 : X ≤ 2 * ε := by
    refine le_of_sq_le_sq (h1.trans ?_) (by linarith)
    nlinarith [sq_nonneg ε]
  calc _ ≤ ∑ ρ, Ω Q.2 ρ * (4 * ((∑ u ∈ slots G Q, b ρ u) / d)) := by
        refine ord_sum_mono hΩ _ fun ρ => ?_
        rw [← mul_div_assoc, mul_div_right_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun u hu =>
          qQ_mul_iter_le hW hS hΩ hf j (child_nontop (Finset.mem_filter.1 hu).1)
    _ = 4 * X := by rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ 8 * ε := by linarith

end CriticalMixing.HardCoreUpper
