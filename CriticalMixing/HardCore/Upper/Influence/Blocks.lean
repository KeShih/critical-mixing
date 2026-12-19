import CriticalMixing.HardCore.Upper.Influence.Subcritical
import CriticalMixing.HardCore.Upper.Influence.Scales

/-!
# Proposition 6.1, sections 1 to 4 of the blueprint: block masses and the terminal factor

Throughout `ℓ` is the activity vector of the conditional law and `h` a field with `|h| ≤ r / 2`.

* `Exc`: the exceptional queries. `exc_mass_le`: at a good row they have static mass at most `δ ^ 14` at
  every depth `1 ≤ l ≤ l₀`.
* `block_le`: `Z_{j h₀}(Q) ≤ ρ ^ j + δ ^ 5` for `j ≤ J₀` at nonexceptional nontop queries.
* `sum_Z_block_le`: the sum of `Z_k` over all levels.
* `xQ_le_deficit`, `terminal_le`: the factor `x` at the last query costs only `C δ⁻²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ h : V → ℝ} {d : ℕ}
  {Ω : V → Ord V → ℝ} {c t : ℝ}

/-! ## Exceptional queries -/

/-- The indicator of the event `E_Q`. -/
def eInd (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (Q : St V) : ℝ :=
  if EQ G d Ω t ℓ Q then 1 else 0

theorem eInd_nonneg (Q : St V) : 0 ≤ eInd G d Ω t ℓ Q := by unfold eInd; split_ifs <;> norm_num

/-- Some block started from `Q` ends in `E` with probability more than `δ ^ 10`. -/
def Exc (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (Q : St V) : Prop :=
  ∃ j < JB t, del t ^ 10 < (sw G d Ω)^[j * hB t] (eInd G d Ω t ℓ) Q

/-- The indicator of the exceptional queries. -/
def excI (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (ℓ : V → ℝ) (Q : St V) : ℝ :=
  if Exc G d Ω t ℓ Q then 1 else 0

theorem excI_nonneg (Q : St V) : 0 ≤ excI G d Ω t ℓ Q := by unfold excI; split_ifs <;> norm_num

theorem excI_sq (Q : St V) : excI G d Ω t ℓ Q ^ 2 = excI G d Ω t ℓ Q := by
  unfold excI; split_ifs <;> norm_num

theorem excI_le (hΩ : IsOrd Ω) (h0 : 0 < t) (h1 : t ≤ 1) (Q : St V) :
    excI G d Ω t ℓ Q ≤
      (del t)⁻¹ ^ 10 * ∑ j ∈ range (JB t), (sw G d Ω)^[j * hB t] (eInd G d Ω t ℓ) Q := by
  have hd := del_pos h0 h1
  have hnn : ∀ j ∈ range (JB t), 0 ≤ (sw G d Ω)^[j * hB t] (eInd G d Ω t ℓ) Q := fun j _ =>
    uw_iter_nonneg hΩ eInd_nonneg _ _
  unfold excI
  split_ifs with h
  · obtain ⟨j, hj, hlt⟩ := h
    have h2 := Finset.single_le_sum hnn (Finset.mem_range.2 hj)
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact hlt.le.trans h2
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg hnn)

/-- (1.2) of the blueprint. -/
theorem exc_mass_le (hΩ : IsOrd Ω) (h0 : 0 < t) (h1 : t ≤ 1) {i : V}
    (hi : ¬BadRow G d Ω t ℓ i) {l : ℕ} (hl : l ∈ Icc 1 (lB t)) :
    (sw G d Ω)^[l] (excI G d Ω t ℓ) (∅, i) ≤ del t ^ 14 := by
  have hd := del_pos h0 h1
  have hnn : ∀ k, 0 ≤ (sw G d Ω)^[k] (eInd G d Ω t ℓ) (∅, i) := fun k =>
    uw_iter_nonneg hΩ eInd_nonneg _ _
  have h2 : prefSum G d Ω t (eInd G d Ω t ℓ) i ≤ del t ^ 24 := not_lt.1 hi
  have h3 : ∑ j ∈ range (JB t), (sw G d Ω)^[l + j * hB t] (eInd G d Ω t ℓ) (∅, i) ≤
      prefSum G d Ω t (eInd G d Ω t ℓ) i :=
    Finset.single_le_sum (f := fun l => ∑ j ∈ range (JB t),
      (sw G d Ω)^[l + j * hB t] (eInd G d Ω t ℓ) (∅, i))
      (fun l _ => Finset.sum_nonneg fun j _ => hnn _) hl
  calc (sw G d Ω)^[l] (excI G d Ω t ℓ) (∅, i)
      ≤ (sw G d Ω)^[l] (fun Q => (del t)⁻¹ ^ 10 *
          ∑ j ∈ range (JB t), (sw G d Ω)^[j * hB t] (eInd G d Ω t ℓ) Q) (∅, i) :=
        uw_iter_mono hΩ (excI_le hΩ h0 h1) l _
    _ = (del t)⁻¹ ^ 10 *
          ∑ j ∈ range (JB t), (sw G d Ω)^[l + j * hB t] (eInd G d Ω t ℓ) (∅, i) := by
        rw [sw, uw_iter_smul, uw_iter_sum]
        simp only [← Function.iterate_add_apply]
    _ ≤ (del t)⁻¹ ^ 10 * del t ^ 24 := by gcongr; exact h3.trans h2
    _ = del t ^ 14 := by
        rw [show 24 = 10 + 14 from rfl, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne',
          one_pow, one_mul]

/-! ## The tilted activities -/

theorem live_fld (Q : St V) : Live (fld ℓ h) Q ↔ Live ℓ Q := by
  simp [Live, fld, Real.exp_ne_zero]

/-- A tilt of size `r / 2` keeps the activities below `e^{-r/2} λ_c`. -/
theorem Sys.fld {r : ℝ} (hS : Sys G d ℓ (Real.exp (-r))) (hh : ∀ v, |h v| ≤ r / 2) :
    Sys G d (fld ℓ h) (Real.exp (-r / 2)) where
  two_le := hS.two_le
  degree_le := hS.degree_le
  nonneg v := mul_nonneg (hS.nonneg v) (Real.exp_pos _).le
  le v := by
    have h1 := hS.le v
    have h2 := (abs_le.1 (hh v)).2
    have h3 := (lamC_pos hS.two_le).le
    calc ℓ v * Real.exp (h v) ≤ Real.exp (-r) * lamC d * Real.exp (r / 2) := by
          gcongr
      _ = Real.exp (-r) * Real.exp (r / 2) * lamC d := by ring
      _ = Real.exp (-r / 2) * lamC d := by rw [← Real.exp_add]; congr 2; ring

/-! ## Block masses -/

/-- The factor lost over one good block. -/
def rhoB (d : ℕ) (t : ℝ) : ℝ := 1 - (aa d - 1000 * del t) * al t

/-- The small-`t` facts used for one block. -/
structure BlockSmall (t : ℝ) : Prop where
  pos : 0 < t
  le_one : t ≤ 1
  del_small : 1000 * del t ≤ 1 / 2
  al_pos : 0 < al t
  al_small : al t ≤ 1 / 2
  hB_le : t * hB t ≤ al t * (1 + del t)

theorem exists_blockSmall : ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → BlockSmall t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and (small_and al_ge (t_mul_hB_le 1))
    (del_le_of_small (show (0 : ℝ) < 1 / 2000 by norm_num))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 t h0 hT
  have ht := hT.trans h2
  have hd := del_pos h0 ht
  have h7 : 0 < del t ^ 1000 := by positivity
  refine ⟨h0, ht, by linarith, by linarith, (al_le h0 ht).trans ?_, by simpa using h5⟩
  calc del t ^ 1000 ≤ del t ^ 1 := del_pow_le_del_pow h0 ht (by norm_num)
    _ ≤ 1 / 2 := by rw [pow_one]; linarith

namespace BlockSmall

variable (b : BlockSmall t)
include b

theorem del_pos : 0 < del t := HardCoreUpper.del_pos b.pos b.le_one

theorem rate_ge (hd : 2 ≤ d) : 1 / 2 ≤ aa d - 1000 * del t := by
  have := one_le_aa hd; have := b.del_small; linarith

theorem rate_le (hd : 2 ≤ d) : aa d - 1000 * del t ≤ 3 / 2 := by
  have := aa_le hd; have := b.del_pos; linarith

theorem one_sub_rho : 1 - rhoB d t = (aa d - 1000 * del t) * al t := by unfold rhoB; ring

theorem rho_le (hd : 2 ≤ d) : rhoB d t ≤ 1 := by
  have := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (b.rate_ge hd)) b.al_pos.le
  unfold rhoB; linarith

theorem rho_nonneg (hd : 2 ≤ d) : 0 ≤ rhoB d t := by
  have h1 : (aa d - 1000 * del t) * al t ≤ 3 / 2 * (1 / 2) :=
    mul_le_mul (b.rate_le hd) b.al_small b.al_pos.le (by norm_num)
  unfold rhoB; linarith

/-- `ρ ^ J₀ ≤ 8 δ²`. -/
theorem rho_pow_le (hd : 2 ≤ d) : rhoB d t ^ JB t ≤ 8 * del t ^ 2 := by
  have h0 := b.del_pos
  have ha := b.al_pos
  have h1 : rhoB d t ≤ Real.exp (-(al t / 2)) := by
    have h2 := Real.add_one_le_exp (-(al t / 2))
    have h3 := mul_le_mul_of_nonneg_right (b.rate_ge hd) ha.le
    unfold rhoB; linarith
  have h2 : 1 / (2 * del t) ≤ JB t * (al t / 2) := by
    have := mul_le_mul_of_nonneg_right (le_JB t) (show 0 ≤ al t / 2 by linarith)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h3 : rhoB d t ^ JB t ≤ Real.exp (-(1 / (2 * del t))) := by
    calc rhoB d t ^ JB t ≤ Real.exp (-(al t / 2)) ^ JB t :=
          pow_le_pow_left₀ (b.rho_nonneg hd) h1 _
      _ = Real.exp (-(JB t * (al t / 2))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine h3.trans ?_
  have h4 := Real.pow_div_factorial_le_exp (1 / (2 * del t)) (by positivity) 2
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans (le_of_eq ?_) h4
  simp only [Nat.factorial]
  field_simp
  norm_num

end BlockSmall

section Block

variable (hc : 0 ≤ c) (hS : Sys G d (fld ℓ h) 1) (hΩ : IsOrd Ω)
  (hF : ∀ ρ Q, Nontop G Q → StepFacts G d (fld ℓ h) c ρ Q) (hh : ∀ v, |h v| ≤ rt t / 2)
  (b : BlockSmall t)

include hc hS hΩ hF hh b

/-- (2.1) of the blueprint. -/
theorem block_step (Q : St V) (hQ : Nontop G Q) :
    Z G Ω (fld ℓ h) (hB t) Q ≤ rhoB d t * 1 + (1 - rhoB d t) * eInd G d Ω t ℓ Q := by
  have h1 := b.rho_le hS.two_le
  have h2 := b.rho_nonneg hS.two_le
  unfold eInd
  split_ifs with hE
  · have := Z_le_one hc hS hΩ hF hQ (hB t)
    linarith
  · by_cases hl : Live ℓ Q
    · have : ¬(1 - (aa d - 1000 * del t) * al t < Z G Ω (fld ℓ h) (hB t) Q) := fun hlt =>
        hE ⟨hl, h, hh, hlt⟩
      rw [rhoB]; linarith
    · rw [Z, Zg_dead (fun h' => hl ((live_fld Q).1 h'))]
      linarith

/-- (2.4) of the blueprint. -/
theorem block_le {Q : St V} (hQ : Nontop G Q) (hE : ¬Exc G d Ω t ℓ Q) :
    ∀ j ≤ JB t, Z G Ω (fld ℓ h) (j * hB t) Q ≤ rhoB d t ^ j + del t ^ 5
  | 0, _ => by
    have := pow_pos b.del_pos 5
    have h2 := Z_zero_le_one (G := G) (Ω := Ω) (ℓ := fld ℓ h) Q
    rw [Nat.zero_mul, pow_zero]; linarith
  | j + 1, hj => by
    have h1 := b.rho_le hS.two_le
    have h2 := b.rho_nonneg hS.two_le
    have hd := b.del_pos
    have h3 : Zg G Ω (fld ℓ h) (eInd G d Ω t ℓ) (j * hB t) Q ≤ del t ^ 5 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine (Zg_sq_le hc hS hΩ hF _ _ Q hQ).trans ?_
      have e : (fun Q' => eInd G d Ω t ℓ Q' ^ 2) = eInd G d Ω t ℓ := by
        funext Q'; unfold eInd; split_ifs <;> norm_num
      rw [e, ← pow_mul]
      refine (uw_iter_le_sw hΩ eInd_nonneg _ _).trans (not_lt.1 fun hlt => hE ⟨j, hj, hlt⟩)
    have ih := block_le hQ hE j (by omega)
    calc Z G Ω (fld ℓ h) ((j + 1) * hB t) Q
        = Zg G Ω (fld ℓ h) (Z G Ω (fld ℓ h) (hB t)) (j * hB t) Q := by
          rw [add_mul, one_mul, Z, Zg_add]
      _ ≤ Zg G Ω (fld ℓ h) (fun Q => rhoB d t * 1 + (1 - rhoB d t) * eInd G d Ω t ℓ Q)
            (j * hB t) Q :=
          Zg_mono hΩ (fun Q' hQ' _ => block_step hc hS hΩ hF hh b Q' hQ') _ _ hQ
      _ = rhoB d t * Z G Ω (fld ℓ h) (j * hB t) Q +
            (1 - rhoB d t) * Zg G Ω (fld ℓ h) (eInd G d Ω t ℓ) (j * hB t) Q :=
          Zg_lin (fun _ => 1) _ _ _ _ _
      _ ≤ rhoB d t * (rhoB d t ^ j + del t ^ 5) + (1 - rhoB d t) * del t ^ 5 :=
          add_le_add (mul_le_mul_of_nonneg_left ih h2)
            (mul_le_mul_of_nonneg_left h3 (by linarith))
      _ = rhoB d t ^ (j + 1) + del t ^ 5 := by ring

end Block

/-! ## The sum over all levels -/

/-- An antitone sequence summed in blocks. -/
theorem sum_blocks_le {u : ℕ → ℝ} (hu : Antitone u) (H : ℕ) : ∀ J : ℕ,
    ∑ k ∈ range (J * H), u k ≤ H * ∑ j ∈ range J, u (j * H)
  | 0 => by simp
  | J + 1 => by
    rw [add_mul, one_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
    refine add_le_add (sum_blocks_le hu H J) ?_
    calc ∑ x ∈ range H, u (J * H + x) ≤ ∑ _x ∈ range H, u (J * H) :=
          Finset.sum_le_sum fun x _ => hu (Nat.le_add_right _ _)
      _ = H * u (J * H) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section Sum

variable (hc : 0 < c) (hc1 : c ≤ 1) (hS : Sys G d (fld ℓ h) (Real.exp (-rt t / 2))) (hΩ : IsOrd Ω)
  (hF : ∀ ρ Q, Nontop G Q → StepFacts G d (fld ℓ h) c ρ Q) (hh : ∀ v, |h v| ≤ rt t / 2)
  (b : BlockSmall t)

include hc hc1 hS hΩ hF hh b

/-- (3.4) of the blueprint. -/
theorem sum_Z_block_le {Q : St V} (hQ : Nontop G Q) (hE : ¬Exc G d Ω t ℓ Q) (N : ℕ) :
    t * ∑ k ∈ range N, Z G Ω (fld ℓ h) k Q ≤ 1 / aa d + (2006 + 144 / c) * del t := by
  have h0 := b.pos
  have ht1 := b.le_one
  have hd := b.del_pos
  have hd1 := del_le_one h0 ht1
  have ha := b.al_pos
  have hr := rt_pos h0 ht1
  have hr1 := rt_le_one h0 ht1
  have hS1 := Sys.sub hr.le hS
  have hrate := b.rate_ge hS.two_le
  have ha1 := one_le_aa hS.two_le
  set u : ℕ → ℝ := fun k => Z G Ω (fld ℓ h) k Q with hu
  have hmono : Antitone u := Z_antitone hc.le hS1 hΩ hF hQ
  have hunn : ∀ k, 0 ≤ u k := fun k => Z_nonneg hΩ k Q
  set n := JB t * hB t with hn
  -- the first `J₀ h₀` levels
  have hgeo : ∑ j ∈ range (JB t), rhoB d t ^ j ≤ 1 / ((aa d - 1000 * del t) * al t) := by
    have h2 : (∑ j ∈ range (JB t), rhoB d t ^ j) * (1 - rhoB d t) ≤ 1 := by
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg (b.rho_nonneg hS.two_le) (JB t)]
    rw [b.one_sub_rho] at h2
    rwa [le_div_iff₀ (mul_pos (by linarith) ha)]
  have hhead : ∑ k ∈ range n, u k ≤
      hB t * (1 / ((aa d - 1000 * del t) * al t) + JB t * del t ^ 5) := by
    refine (sum_blocks_le hmono (hB t) (JB t)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∑ j ∈ range (JB t), u (j * hB t) ≤ ∑ j ∈ range (JB t), (rhoB d t ^ j + del t ^ 5) :=
          Finset.sum_le_sum fun j hj =>
            block_le hc.le hS1 hΩ hF hh b hQ hE j (Finset.mem_range.1 hj).le
      _ = ∑ j ∈ range (JB t), rhoB d t ^ j + JB t * del t ^ 5 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by linarith
  -- the tail
  have hJ : u n ≤ 9 * del t ^ 2 := by
    have h2 := block_le hc.le hS1 hΩ hF hh b hQ hE (JB t) le_rfl
    have h3 := b.rho_pow_le hS.two_le
    have h4 : del t ^ 5 ≤ del t ^ 2 := del_pow_le_del_pow h0 ht1 (by norm_num)
    linarith
  have htail : ∀ k, u (n + k) ≤ Real.exp (-(c / 8 * rt t) * k) * u n := by
    intro k
    have h2 : u (n + k) ≤ Zg G Ω (fld ℓ h) (fun _ => Real.exp (-(c / 8 * rt t) * k) * 1) n Q := by
      rw [hu]
      simp only [Z]
      rw [Zg_add]
      refine Zg_mono hΩ (fun Q' hQ' _ => ?_) _ _ hQ
      refine (Z_exp_le hc.le hr.le hr1 hS hΩ hF k Q' hQ').trans (le_of_eq ?_)
      rw [mul_one]; congr 1; ring
    rwa [Zg_smul] at h2
  have hsum : ∑ k ∈ range N, u k ≤ ∑ k ∈ range n, u k + 2 / (c / 8 * rt t) * u n := by
    calc ∑ k ∈ range N, u k ≤ ∑ k ∈ range (n + N), u k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Nat.le_add_left _ _)) fun k _ _ => hunn k
      _ = ∑ k ∈ range n, u k + ∑ k ∈ range N, u (n + k) := Finset.sum_range_add _ _ _
      _ ≤ ∑ k ∈ range n, u k + ∑ k ∈ range N, Real.exp (-(c / 8 * rt t) * k) * u n :=
          add_le_add le_rfl (Finset.sum_le_sum fun k _ => htail k)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hunn n))
          exact sum_exp_le (by positivity) (by nlinarith) N
  -- the three contributions
  have e1 : t * hB t * (1 / ((aa d - 1000 * del t) * al t)) ≤ 1 / aa d + 2002 * del t := by
    have hp : 0 < aa d - 1000 * del t := by linarith
    calc t * hB t * (1 / ((aa d - 1000 * del t) * al t))
        ≤ al t * (1 + del t) * (1 / ((aa d - 1000 * del t) * al t)) :=
          mul_le_mul_of_nonneg_right b.hB_le (by positivity)
      _ = (1 + del t) / (aa d - 1000 * del t) := by field_simp
      _ ≤ 1 / aa d + 2002 * del t := by
          rw [div_le_iff₀ hp]
          have h2 : 1 / aa d * aa d = 1 := by field_simp
          have h3 : 1 / aa d ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1
          have h4 : del t * (1 / aa d) ≤ del t * 1 := mul_le_mul_of_nonneg_left h3 hd.le
          have h5 : del t * (1 / 2) ≤ del t * (aa d - 1000 * del t) :=
            mul_le_mul_of_nonneg_left hrate hd.le
          nlinarith
  have e2 : t * hB t * (JB t * del t ^ 5) ≤ 4 * del t := by
    have h2 : t * hB t ≤ 2 * al t := by
      refine b.hB_le.trans ?_
      nlinarith
    calc t * hB t * (JB t * del t ^ 5)
        ≤ 2 * al t * (2 / (del t * al t) * del t ^ 5) := by
          gcongr
          exact JB_le h0 ht1 ha
      _ = 4 * del t ^ 4 := by field_simp; norm_num
      _ ≤ 4 * del t ^ 1 := by gcongr 4 * ?_; exact del_pow_le_del_pow h0 ht1 (by norm_num)
      _ = _ := by rw [pow_one]
  have e3 : t * (2 / (c / 8 * rt t) * u n) ≤ 144 / c * del t := by
    calc t * (2 / (c / 8 * rt t) * u n) ≤ t * (2 / (c / 8 * rt t) * (9 * del t ^ 2)) := by gcongr
      _ = 144 / c * del t := by rw [rt]; field_simp; norm_num
  calc t * ∑ k ∈ range N, u k
      ≤ t * (hB t * (1 / ((aa d - 1000 * del t) * al t) + JB t * del t ^ 5) +
          2 / (c / 8 * rt t) * u n) := by gcongr; linarith
    _ = t * hB t * (1 / ((aa d - 1000 * del t) * al t)) + t * hB t * (JB t * del t ^ 5) +
          t * (2 / (c / 8 * rt t) * u n) := by ring
    _ ≤ _ := by linarith

end Sum

/-! ## The terminal factor -/

theorem ord_one_sub (hΩ : IsOrd Ω) (v : V) (f : Ord V → ℝ) :
    ∑ ρ, Ω v ρ * (1 - f ρ) = 1 - ∑ ρ, Ω v ρ * f ρ := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (hΩ v).sum_eq_one]

/-- (4.2) of the blueprint. -/
theorem xQ_le_deficit (hW : WeitzRecursion) (hc : 0 < c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {δ : ℝ} (hδ : 0 < δ) {Q : St V}
    (hQ : Nontop G Q) (hl : Live ℓ Q) :
    xQ G d ℓ Q ≤ (1 + δ) * Z G Ω ℓ 0 Q + 8 / (c * δ ^ 2) * (Z G Ω ℓ 0 Q - Z G Ω ℓ 1 Q) := by
  have hZ0 : Z G Ω ℓ 0 Q = 1 := by rw [Z, Zg, ite_eq_left hl]
  have hZ1 := Z_le_one hc.le hS hΩ hF hQ 1
  have hcoef : 0 ≤ 8 / (c * δ ^ 2) := by positivity
  rw [hZ0, mul_one]
  by_cases hp : d * pr G ℓ Q ≤ 1 + δ
  · have h1 : xQ G d ℓ Q ≤ 1 + δ := by
      rw [xQ, Real.sqrt_le_left (by linarith)]
      nlinarith
    have := mul_nonneg hcoef (sub_nonneg.2 hZ1)
    linarith
  · push Not at hp
    have h1 : c * δ ^ 2 / 2 ≤ 1 - Z G Ω ℓ 1 Q := by
      have h2 : ∀ ρ, c * δ ^ 2 / 2 ≤ 1 - ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) := by
        intro ρ
        have h3 := (hF ρ Q hQ).deficit.trans (hF ρ Q hQ).compare
        have h4 : ℓ Q.2 / lamC d ≤ 1 := (div_le_one (lamC_pos hS.two_le)).2 (hS.le_lamC _)
        have h5 : c * δ ^ 2 ≤ c * ((d * pr G ℓ Q - 1) ^ 2 + (1 - ℓ Q.2 / lamC d)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hc.le
        linarith
      have h3 : Z G Ω ℓ 1 Q ≤ ∑ ρ, Ω Q.2 ρ * ∑ u ∈ slots G Q, Kc G ℓ Q (child G ρ Q u) := by
        rw [Z, Zg_succ_slots]
        exact ord_sum_mono hΩ _ fun ρ => Finset.sum_le_sum fun u _ =>
          mul_le_of_le_one_right (Kc_nonneg _ _) (Z_zero_le_one _)
      have h4 := ord_sum_mono hΩ Q.2 h2
      rw [ord_sum_const hΩ, ord_one_sub hΩ] at h4
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hcoef
    have h3 : 8 / (c * δ ^ 2) * (c * δ ^ 2 / 2) = 4 := by field_simp; norm_num
    have h4 := xQ_le hW hS Q
    linarith

/-- (4.4) of the blueprint. -/
theorem terminal_le (hW : WeitzRecursion) (hc : 0 < c) (hS : Sys G d ℓ 1) (hΩ : IsOrd Ω)
    (hF : ∀ ρ Q, Nontop G Q → StepFacts G d ℓ c ρ Q) {δ : ℝ} (hδ : 0 < δ) {Q : St V}
    (hQ : Nontop G Q) (k : ℕ) :
    xQ G d ℓ Q * Phi G Ω ℓ k Q ≤
      (1 + δ) * ∑ j ∈ range k, Z G Ω ℓ j Q + 8 / (c * δ ^ 2) := by
  have hcoef : 0 ≤ 8 / (c * δ ^ 2) := by positivity
  have h1 : ∀ j, Zg G Ω ℓ (xQ G d ℓ) j Q ≤
      (1 + δ) * Z G Ω ℓ j Q + 8 / (c * δ ^ 2) * (Z G Ω ℓ j Q - Z G Ω ℓ (j + 1) Q) := by
    intro j
    have h2 := Zg_mono hΩ (f := xQ G d ℓ) (g := fun Q => (1 + δ + 8 / (c * δ ^ 2)) * Z G Ω ℓ 0 Q +
      -(8 / (c * δ ^ 2)) * Z G Ω ℓ 1 Q)
      (fun Q' hQ' hl => (xQ_le_deficit hW hc hS hΩ hF hδ hQ' hl).trans (le_of_eq (by ring))) j Q hQ
    rw [Zg_lin] at h2
    simp only [Z] at h2 ⊢
    rw [← Zg_add, ← Zg_add, Nat.add_zero] at h2
    linarith
  rw [xQ_mul_Phi hS.nonneg]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub']
  have h3 := Z_zero_le_one (G := G) (Ω := Ω) (ℓ := ℓ) Q
  have h4 := Z_nonneg (G := G) (ℓ := ℓ) hΩ k Q
  have h5 : 8 / (c * δ ^ 2) * (Z G Ω ℓ 0 Q - Z G Ω ℓ k Q) ≤ 8 / (c * δ ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  linarith

end CriticalMixing.HardCoreUpper
