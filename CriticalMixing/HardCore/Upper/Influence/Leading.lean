import CriticalMixing.HardCore.Upper.Influence.Blocks
import CriticalMixing.HardCore.Upper.Influence.Capped

/-!
# Proposition 6.1(ii): the leading constant of an influence row

Section 8 of the blueprint: `t Φ_top ≤ 1 + C δ` at every free root outside the exceptional set.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ h : V → ℝ} {d : ℕ}
  {Ω : V → Ord V → ℝ} {c t : ℝ}

/-- All facts for small `t` used in the proof. -/
structure LeadSmall (c t : ℝ) : Prop extends BlockSmall t where
  t_le : t ≤ c / 8 * del t ^ 3
  t_le' : t ≤ 1 / 400 * del t ^ 4

theorem exists_leadSmall (hc : 0 < c) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → LeadSmall c t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and exists_blockSmall
    (small_and (le_mul_del_pow 3 (show 0 < c / 8 by positivity))
      (le_mul_del_pow 4 (show (0 : ℝ) < 1 / 400 by norm_num)))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 t h0 hT
  exact ⟨h4, h5, h6⟩

/-- The constant of (3.4). -/
def leadC₂ (c : ℝ) : ℝ := 2006 + 144 / c

theorem leadC₂_pos (hc : 0 < c) : 0 < leadC₂ c := by unfold leadC₂; positivity

section Root

variable (hW : WeitzRecursion) (hc : 0 < c) (hc1 : c ≤ 1)
  (hS : Sys G d (fld ℓ h) (Real.exp (-rt t / 2))) (hΩ : IsOrd Ω)
  (hF : ∀ ρ Q, Nontop G Q → StepFacts G d (fld ℓ h) c ρ Q) (hh : ∀ v, |h v| ≤ rt t / 2)
  (b : LeadSmall c t)

include hW hc hc1 hS hΩ hF hh b

/-- (4.5) of the blueprint. -/
theorem terminal_good {Q : St V} (hQ : Nontop G Q) (hE : ¬Exc G d Ω t ℓ Q) (k : ℕ) :
    t * (xQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q) ≤
      1 / aa d + (2 + 2 * leadC₂ c) * del t := by
  have h0 := b.pos
  have hd := b.toBlockSmall.del_pos
  have hd1 := del_le_one h0 b.le_one
  have hS1 := Sys.sub (rt_pos h0 b.le_one).le hS
  have h1 := terminal_le hW hc hS1 hΩ hF hd hQ k
  have h2 := sum_Z_block_le hc hc1 hS hΩ hF hh b.toBlockSmall hQ hE k
  have h3 : t * (8 / (c * del t ^ 2)) ≤ del t := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := b.t_le
    calc t * 8 ≤ c / 8 * del t ^ 3 * 8 := by gcongr
      _ = del t * (c * del t ^ 2) := by ring
  have ha : 1 / aa d ≤ 1 := by
    have := one_le_aa hS.two_le
    rw [div_le_one (by linarith)]; exact this
  have hC := leadC₂_pos hc
  have h4 : t * ∑ j ∈ range k, Z G Ω (fld ℓ h) j Q ≤ 1 / aa d + leadC₂ c * del t := h2
  have h5 : del t * (1 / aa d) ≤ del t := mul_le_of_le_one_right hd.le ha
  have h6 : leadC₂ c * del t * del t ≤ leadC₂ c * del t :=
    mul_le_of_le_one_right (by positivity) hd1
  calc t * (xQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q)
      ≤ t * ((1 + del t) * ∑ j ∈ range k, Z G Ω (fld ℓ h) j Q + 8 / (c * del t ^ 2)) := by gcongr
    _ = (1 + del t) * (t * ∑ j ∈ range k, Z G Ω (fld ℓ h) j Q) + t * (8 / (c * del t ^ 2)) := by
        ring
    _ ≤ (1 + del t) * (1 / aa d + leadC₂ c * del t) + del t := by gcongr
    _ = 1 / aa d + del t * (1 / aa d) + leadC₂ c * del t + leadC₂ c * del t * del t + del t := by
        ring
    _ ≤ _ := by linarith

/-- The value of the capped quantity at a nonexceptional stop. -/
def leadβ (c t : ℝ) (d : ℕ) : ℝ := 1 / aa d + (4 + 3 * (2 + 2 * leadC₂ c)) * del t

omit hW hc1 hS hΩ hF hh in
theorem leadβ_nonneg : 0 ≤ leadβ c t d := by
  have hd := b.toBlockSmall.del_pos
  have hC := leadC₂_pos hc
  have : 0 ≤ aa d := by unfold aa; positivity
  unfold leadβ
  positivity

theorem stop_good {Q : St V} (hQ : Nontop G Q) (hE : ¬Exc G d Ω t ℓ Q) (k : ℕ)
    (hstop : |d * pr G (fld ℓ h) Q - 1| ≤ del t) :
    t * (capQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q) ≤ leadβ c t d := by
  have h0 := b.pos
  have hd := b.toBlockSmall.del_pos
  have hds : del t ≤ 1 / 2 := by have := b.del_small; linarith
  have hPhi := Phi_nonneg (G := G) (Ω := Ω) hS.nonneg hΩ k Q
  have hC := leadC₂_pos hc
  obtain ⟨hs1, hs2⟩ := abs_le.1 hstop
  have hx0 := xQ_nonneg (G := G) (d := d) (ℓ := fld ℓ h) Q
  have hx : 1 - del t ≤ xQ G d (fld ℓ h) Q := by
    refine le_of_sq_le_sq ?_ hx0
    rw [xQ_sq hS.nonneg]
    nlinarith
  have hcap : capQ G d (fld ℓ h) Q ≤ (1 + 4 * del t) * xQ G d (fld ℓ h) Q := by
    have h1 : capQ G d (fld ℓ h) Q ≤ 1 + del t := max_le (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 + 4 * del t by linarith)
    nlinarith
  have ha : 1 / aa d ≤ 1 := by
    have := one_le_aa hS.two_le
    rw [div_le_one (by linarith)]; exact this
  have h3 := terminal_good hW hc hc1 hS hΩ hF hh b hQ hE k
  set C₃ := 2 + 2 * leadC₂ c with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  calc t * (capQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q)
      ≤ t * ((1 + 4 * del t) * xQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q) := by gcongr
    _ = (1 + 4 * del t) * (t * (xQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q)) := by ring
    _ ≤ (1 + 4 * del t) * (1 / aa d + C₃ * del t) := by gcongr
    _ = 1 / aa d + 4 * (del t * (1 / aa d)) + C₃ * del t + 4 * (C₃ * del t * del t) := by ring
    _ ≤ 1 / aa d + 4 * del t + C₃ * del t + 4 * (C₃ * del t * (1 / 2)) := by
        gcongr
        exact mul_le_of_le_one_right hd.le ha
    _ = leadβ c t d := by rw [leadβ, ← hC₃]; ring

/-- The rough bound (5.3) of the blueprint. -/
theorem rough_cap (Q : St V) (k : ℕ) :
    t * (capQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q) ≤ 6400 / c / del t := by
  have h0 := b.pos
  have hd := b.toBlockSmall.del_pos
  have hr := rt_pos h0 b.le_one
  have hS1 := Sys.sub hr.le hS
  have h1 := Phi_le hW hc hc1 hr (rt_le_one h0 b.le_one) hS hΩ hF Q k
  have hPhi := Phi_nonneg (G := G) (Ω := Ω) hS.nonneg hΩ k Q
  calc t * (capQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q)
      ≤ t * (16 * (400 / c / rt t)) := by gcongr; exact capQ_le hW hS1 Q
    _ = 6400 / c / del t := by rw [rt]; field_simp; norm_num

/-- The row at a good root, before the choice of constants. -/
theorem root_le {i : V} (hl : ℓ i ≠ 0) (hi : ¬BadRow G d Ω t ℓ i) (k : ℕ) :
    t * Phi G Ω (fld ℓ h) (k + 1) (∅, i) ≤
      t + aa d * (leadβ c t d + 16 * t * lB t + 6400 / c / del t * Real.exp (-(c / del t))) +
        6400 / c / del t * (lB t * (8 * del t ^ 7)) := by
  have h0 := b.pos
  have ht1 := b.le_one
  have hd := b.toBlockSmall.del_pos
  have hd1 := del_le_one h0 ht1
  have hS1 := Sys.sub (rt_pos h0 ht1).le hS
  have hdn : 0 < d := by have := hS.two_le; omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdn
  have hβ : 0 ≤ leadβ c t d := leadβ_nonneg hc b
  set Γ : ℝ := 6400 / c / del t with hΓdef
  have hΓ : 0 ≤ Γ := by positivity
  set s : ℕ := ⌈(del t)⁻¹ ^ 3⌉₊ with hs
  have hlB : lB t = 2 * s + 1 := rfl
  -- the mass that never stops
  have hθ : 0 ≤ 1 - c * del t ^ 2 := by
    have : c * del t ^ 2 ≤ 1 * 1 := mul_le_mul hc1 (del_pow_le_one h0 ht1 2) (by positivity)
      zero_le_one
    linarith
  have hrun : (1 - c * del t ^ 2) ^ s ≤ Real.exp (-(c / del t)) := by
    calc (1 - c * del t ^ 2) ^ s ≤ Real.exp (-(c * del t ^ 2)) ^ s := by
          refine pow_le_pow_left₀ hθ ?_ _
          linarith [Real.add_one_le_exp (-(c * del t ^ 2))]
      _ = Real.exp (-(c * del t ^ 2 * s)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          calc c / del t = c * del t ^ 2 * (del t)⁻¹ ^ 3 := by field_simp
            _ ≤ c * del t ^ 2 * s := by gcongr; exact Nat.le_ceil _
  -- the expansion below the top
  have hexp : ∀ Q, Nontop G Q → t * (capQ G d (fld ℓ h) Q * Phi G Ω (fld ℓ h) k Q) ≤
      (leadβ c t d + 16 * t * lB t + Γ * Real.exp (-(c / del t))) +
        Γ * ∑ j ∈ range (lB t), (TT G d Ω (fld ℓ h))^[j] (excI G d Ω t ℓ) Q := by
    intro Q hQ
    have h1 := capped_expand hc.le hc1 hS1 hΩ hF (δ := del t) hW h0.le hβ hΓ
      (excI G d Ω t ℓ) excI_nonneg (rough_cap hW hc hc1 hS hΩ hF hh b)
      (fun Q k hQ hstop => by
        by_cases hE : Exc G d Ω t ℓ Q
        · have := rough_cap hW hc hc1 hS hΩ hF hh b Q k
          rw [excI, ite_eq_left hE, mul_one]
          linarith
        · have := stop_good hW hc hc1 hS hΩ hF hh b hQ hE k hstop
          rw [excI, ite_eq_right hE, mul_zero, add_zero]
          exact this) (2 * s) Q k hQ
    have h2 := (RR_le hc.le hc1 hS1 hΩ hF hd.le hd1 s Q hQ).trans hrun
    have h3 := mul_le_mul_of_nonneg_left h2 hΓ
    rw [hlB]
    rw [mul_add Γ] at h1
    push_cast at h1 ⊢
    linarith
  -- the top step
  have hlive : Live (fld ℓ h) ((∅, i) : St V) := (live_fld _).2 ⟨Finset.notMem_empty _, hl⟩
  set A₀ := leadβ c t d + 16 * t * lB t + Γ * Real.exp (-(c / del t)) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  set E := excI G d Ω t ℓ with hEdef
  have hterm : ∀ ρ, t * ∑ u ∈ slots G (∅, i), pr G (fld ℓ h) (child G ρ (∅, i) u) *
      Phi G Ω (fld ℓ h) k (child G ρ (∅, i) u) ≤
      aa d * A₀ + Γ * ∑ j ∈ range (lB t), ∑ u ∈ slots G (∅, i),
        qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
          (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u) := by
    intro ρ
    have h1 : ∑ u ∈ slots G (∅, i), qQ G d (fld ℓ h) (child G ρ (∅, i) u) ≤ aa d := by
      calc _ ≤ ∑ _u ∈ slots G (∅, i), (1 / d : ℝ) := Finset.sum_le_sum fun u _ => qQ_le hdn _
        _ = (slots G (∅, i)).card / d := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ aa d := by
            unfold aa
            refine div_le_div_of_nonneg_right ?_ hdr.le
            exact_mod_cast card_slots_le hS.degree_le _
    calc _ = ∑ u ∈ slots G (∅, i), qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
          (t * (capQ G d (fld ℓ h) (child G ρ (∅, i) u) *
            Phi G Ω (fld ℓ h) k (child G ρ (∅, i) u))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← qQ_mul_capQ (d := d) (child G ρ (∅, i) u)]; ring
      _ ≤ ∑ u ∈ slots G (∅, i), qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
          (A₀ + Γ * ∑ j ∈ range (lB t), (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u)) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            (hexp _ (child_nontop (Finset.mem_filter.1 hu).1)) (qQ_nonneg hS.nonneg _)
      _ = (∑ u ∈ slots G (∅, i), qQ G d (fld ℓ h) (child G ρ (∅, i) u)) * A₀ +
          Γ * ∑ j ∈ range (lB t), ∑ u ∈ slots G (∅, i),
            qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
              (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u) := by
          rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := by gcongr
  have hexc : ∀ j ∈ range (lB t), ∑ ρ, Ω i ρ * ∑ u ∈ slots G (∅, i),
      qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
        (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u) ≤ 8 * del t ^ 7 := by
    intro j hj
    refine top_coeff_le hW hc.le hS1 hΩ hF (excI_nonneg) (excI_sq) j (∅, i) (by positivity) ?_
    rw [← pow_mul]
    exact exc_mass_le hΩ h0 ht1 hi (Finset.mem_Icc.2 ⟨by omega, by
      have := Finset.mem_range.1 hj; omega⟩)
  rw [Phi_succ_slots k hlive, mul_add, mul_one, add_assoc]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  calc ∑ ρ, t * (Ω i ρ * ∑ u ∈ slots G (∅, i), pr G (fld ℓ h) (child G ρ (∅, i) u) *
          Phi G Ω (fld ℓ h) k (child G ρ (∅, i) u))
      ≤ ∑ ρ, Ω i ρ * (aa d * A₀ + Γ * ∑ j ∈ range (lB t), ∑ u ∈ slots G (∅, i),
          qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
            (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u)) := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hterm ρ) ((hΩ i).nonneg ρ)
    _ = aa d * A₀ + Γ * ∑ j ∈ range (lB t), ∑ ρ, Ω i ρ * ∑ u ∈ slots G (∅, i),
          qQ G d (fld ℓ h) (child G ρ (∅, i) u) *
            (TT G d Ω (fld ℓ h))^[j] E (child G ρ (∅, i) u) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [ord_sum_const hΩ, Finset.sum_comm (s := range (lB t)), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [mul_left_comm, Finset.mul_sum (range (lB t))]
    _ ≤ aa d * A₀ + Γ * (lB t * (8 * del t ^ 7)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hΓ)
        refine (Finset.sum_le_sum hexc).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Root

/-- Proposition 6.1(ii). -/
theorem leadingConstant (h1 : WeitzRecursion) (h2 : SquaredContraction) : LeadingConstant := by
  obtain ⟨c, hc, hc1, hF⟩ := exists_stepFacts h1 h2
  obtain ⟨T, hT0, hT1, hT⟩ := exists_leadSmall hc
  obtain ⟨Ce, hCe, hexp⟩ := exp_neg_div_del_le 2 hc
  set C₄ : ℝ := 4 + 3 * (2 + 2 * leadC₂ c) with hC₄
  have hC₂ := leadC₂_pos hc
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨1 + 3 / 2 * C₄ + 9600 / c * Ce + 256000 / c, T, by positivity, hT0, ?_⟩
  intro V _ _ G d ℓ Ω t h0 htT hS hΩ i hl hi h hh k
  have b := hT t h0 htT
  have ht1 := b.le_one
  have hd := b.toBlockSmall.del_pos
  have hd1 := del_le_one h0 ht1
  have hS' := Sys.fld hS hh
  have hS1 := Sys.sub (rt_pos h0 ht1).le hS'
  have hK : 0 ≤ (1 + 3 / 2 * C₄ + 9600 / c * Ce + 256000 / c) * del t := by positivity
  rw [le_div_iff₀ h0, mul_comm]
  cases k with
  | zero => rw [Phi, mul_zero]; linarith
  | succ k =>
  refine (root_le h1 hc hc1 hS' hΩ (hF V G d (fld ℓ h) hS1) hh b hl hi k).trans ?_
  have ha1 := one_le_aa hS.two_le
  have ha2 := aa_le hS.two_le
  have hl1 := lB_le h0 ht1
  have hinv := one_le_pow₀ (one_le_del_inv h0 ht1) (n := 3)
  -- additive terms
  have e1 : t + 24 * (t * lB t) ≤ del t := by
    have h3 : t * lB t ≤ t * (5 * (del t)⁻¹ ^ 3) := by gcongr
    have h4 : t ≤ t * (del t)⁻¹ ^ 3 := le_mul_of_one_le_right h0.le hinv
    have h5 : t * (del t)⁻¹ ^ 3 ≤ 1 / 400 * del t := by
      calc t * (del t)⁻¹ ^ 3 ≤ 1 / 400 * del t ^ 4 * (del t)⁻¹ ^ 3 := by gcongr; exact b.t_le'
        _ = 1 / 400 * del t := by field_simp
    linarith
  -- the main term
  have e2 : aa d * leadβ c t d ≤ 1 + 3 / 2 * C₄ * del t := by
    have h3 : aa d * (1 / aa d) = 1 := by field_simp
    have h4 : aa d * (C₄ * del t) ≤ 3 / 2 * (C₄ * del t) := by gcongr
    rw [leadβ, ← hC₄, mul_add, h3]
    linarith
  -- the mass that never stops
  have e3 : aa d * (6400 / c / del t * Real.exp (-(c / del t))) ≤ 9600 / c * Ce * del t := by
    calc _ ≤ 3 / 2 * (6400 / c / del t * (Ce * del t ^ 2)) := by
          gcongr
          exact hexp t h0 ht1
      _ = _ := by field_simp; norm_num
  -- the exceptional stops
  have e4 : 6400 / c / del t * (lB t * (8 * del t ^ 7)) ≤ 256000 / c * del t := by
    calc _ ≤ 6400 / c / del t * (5 * (del t)⁻¹ ^ 3 * (8 * del t ^ 7)) := by gcongr
      _ = 256000 / c * del t ^ 3 := by field_simp; norm_num
      _ ≤ 256000 / c * del t ^ 1 := by
          gcongr 256000 / c * ?_
          exact del_pow_le_del_pow h0 ht1 (by norm_num)
      _ = _ := by rw [pow_one]
  have e5 : aa d * (16 * t * lB t) ≤ 24 * (t * lB t) := by
    calc aa d * (16 * t * lB t) ≤ 3 / 2 * (16 * t * lB t) := by gcongr
      _ = _ := by ring
  rw [mul_add (aa d), mul_add (aa d)]
  linarith

end CriticalMixing.HardCoreUpper
