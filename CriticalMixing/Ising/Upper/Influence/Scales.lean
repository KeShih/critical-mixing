import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scales

For `ρ = ε ^ 14` the proof uses paths of length `N = ⌈1 / (ρ ε)⌉`, subtrees of depth `D = ⌈ε ^ (-4)⌉` and side
branches of length `L = log_d (1 / ε)`. `Scale` records the inequalities that are used, `exists_scale` proves them, and
the remaining lemmas are the final numerical estimates.
-/

noncomputable section

namespace CriticalMixing.IsingUpper.Influence

/-- The inequalities between the scales. -/
structure Scale (d : ℕ) (ε ρ : ℝ) (N D L : ℕ) : Prop where
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 128
  rho_eq : ρ = ε ^ 14
  N_le : ρ * (N + 1) ≤ 2 / ε
  N_ge : 1 / ε ≤ ρ * (N + 1)
  D_le : (D : ℝ) + 1 ≤ 2 / ε ^ 4
  D_ge : 1 ≤ ε ^ 4 * D
  pow_le : (d : ℝ) ^ L ≤ 1 / ε
  inv_pow_le : ((d : ℝ)⁻¹) ^ (L + 1) ≤ ε
  ball_le : ((d : ℝ) + 2) ^ L ≤ 1 / ε ^ 2
  L_le : (L : ℝ) ≤ 1 / ε
  L_le_D : 2 * L ≤ D
  log_le : 1 + Real.log (N + 1) ≤ 17 / ε

theorem exists_scale {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 128) :
    ∃ N D L : ℕ, Scale d ε (ε ^ 14) N D L := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hε1 : ε ≤ 1 := by linarith
  have hinv : 128 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  have hinv0 : 0 < 1 / ε := by positivity
  set N := ⌈1 / (ε ^ 14 * ε)⌉₊ with hN
  set D := ⌈1 / ε ^ 4⌉₊ with hD
  set L := Nat.log d ⌊1 / ε⌋₊ with hL
  have hN1 : 1 / (ε ^ 14 * ε) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < 1 / (ε ^ 14 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD1 : 1 / ε ^ 4 ≤ D := Nat.le_ceil _
  have hD2 : (D : ℝ) < 1 / ε ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfl : ⌊1 / ε⌋₊ ≠ 0 := by
    rw [Ne, Nat.floor_eq_zero, not_lt]; linarith
  have hpow : (d : ℝ) ^ L ≤ 1 / ε := by
    have : d ^ L ≤ ⌊1 / ε⌋₊ := Nat.pow_log_le_self d hfl
    calc (d : ℝ) ^ L ≤ (⌊1 / ε⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ 1 / ε := Nat.floor_le hinv0.le
  have hpow2 : 1 / ε < (d : ℝ) ^ (L + 1) := by
    have : ⌊1 / ε⌋₊ < d ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 := (Nat.floor_lt hinv0.le).1 this
    exact_mod_cast h2
  have e14 : ε ^ 14 ≤ 1 / 2 := by
    have : ε ^ 14 ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
    rw [pow_one] at this; linarith
  have e4 : ε ^ 4 ≤ ε := by
    have : ε ^ 4 ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
    rwa [pow_one] at this
  have hnle : ε ^ 14 * ((N : ℝ) + 1) ≤ 2 / ε := by
    have h2 : ε ^ 14 * ((N : ℝ) + 1) ≤ ε ^ 14 * (1 / (ε ^ 14 * ε) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ε ^ 14 * (1 / (ε ^ 14 * ε) + 2) = 1 / ε + 2 * ε ^ 14 := by field_simp
    have h4 : 2 / ε = 1 / ε + 1 / ε := by ring
    rw [h4]; linarith
  have hLle : (L : ℝ) ≤ 1 / ε := by
    refine le_trans ?_ hpow
    have : L < d ^ L := Nat.lt_pow_self (by omega)
    exact_mod_cast this.le
  refine ⟨N, D, L, h0, h1, rfl, hnle, ?_, ?_, ?_, hpow, ?_, ?_, hLle, ?_, ?_⟩
  · have h2 : ε ^ 14 * (1 / (ε ^ 14 * ε)) ≤ ε ^ 14 * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ε ^ 14 * (1 / (ε ^ 14 * ε)) = 1 / ε := by field_simp
    linarith
  · have h2 : 2 ≤ 1 / ε ^ 4 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 2 / ε ^ 4 = 1 / ε ^ 4 + 1 / ε ^ 4 := by ring
    rw [h3]; linarith
  · rw [div_le_iff₀ (by positivity)] at hD1; linarith
  · rw [inv_pow]
    refine inv_le_of_inv_le₀ h0 ?_
    rw [← one_div]; exact hpow2.le
  · have h2 : ((d : ℝ) + 2) ≤ (d : ℝ) ^ 2 := by nlinarith
    calc ((d : ℝ) + 2) ^ L ≤ ((d : ℝ) ^ 2) ^ L := pow_le_pow_left₀ (by positivity) h2 L
      _ = ((d : ℝ) ^ L) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (1 / ε) ^ 2 := pow_le_pow_left₀ (by positivity) hpow 2
      _ = 1 / ε ^ 2 := by rw [one_div_pow]
  · have h2 : 2 * (L : ℝ) ≤ D := by
      refine le_trans ?_ hD1
      have h3 : 2 * (1 / ε) ≤ 1 / ε ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have h4 : 2 * (1 / ε) * ε ^ 4 = 2 * ε ^ 3 := by field_simp
        have h5 : ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le hε1 (by norm_num)
        rw [pow_one] at h5
        rw [h4]; linarith
      linarith
    exact_mod_cast h2
  · have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h2 : (N : ℝ) + 1 ≤ 2 / ε ^ 15 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_right hnle h0.le
      have h4 : 2 / ε * ε = 2 := by field_simp
      rw [h4] at h3
      calc ((N : ℝ) + 1) * ε ^ 15 = ε ^ 14 * ((N : ℝ) + 1) * ε := by ring
        _ ≤ 2 := h3
    have h3 : Real.log ((N : ℝ) + 1) ≤ Real.log 2 + 15 * Real.log (1 / ε) := by
      refine (Real.log_le_log hNpos h2).trans (le_of_eq ?_)
      rw [show 2 / ε ^ 15 = 2 * (1 / ε) ^ 15 by rw [one_div_pow]; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have h4 := Real.log_le_sub_one_of_pos hinv0
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h6 : 17 / ε = 17 * (1 / ε) := by ring
    rw [h6]; linarith

variable {d N D L : ℕ} {ε ρ : ℝ}

theorem pow_le_eps (h0 : 0 < ε) (h1 : ε ≤ 1 / 128) {k : ℕ} (hk : 1 ≤ k) : ε ^ k ≤ ε := by
  have : ε ^ k ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le (by linarith) hk
  rwa [pow_one] at this

/-- The fields contribute little up to depth `D`. -/
theorem Scale.field_le (h : Scale d ε ρ N D L) : 16 * ρ * (D + 1) ≤ ε ^ 2 / 2 := by
  have h0 := h.eps_pos
  have h1 : 16 * ρ * ((D : ℝ) + 1) ≤ 16 * ε ^ 14 * (2 / ε ^ 4) := by
    rw [h.rho_eq]; exact mul_le_mul_of_nonneg_left h.D_le (by positivity)
  refine h1.trans ?_
  have e : 16 * ε ^ 14 * (2 / ε ^ 4) = ε ^ 2 * (32 * ε ^ 8) := by field_simp; ring
  have h2 := pow_le_eps h0 h.eps_le (k := 8) (by norm_num)
  rw [e]
  nlinarith [sq_nonneg ε, h.eps_le]

/-- **The mean at the root** with these scales. -/
theorem Scale.mean_le (h : Scale d ε ρ N D L) (hd : 2 ≤ d) {C α BW : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α)
    (hα : (d : ℝ)⁻¹ - 2 * ((d : ℝ)⁻¹) ^ (L + 1) ≤ α) (hBW : BW ≤ (17 * C + 8) / ε ^ 9) :
    ρ + (1 + (d : ℝ)⁻¹) / (1 + α) + ρ ^ 2 * (N + 1) * ((1 + (d : ℝ)⁻¹) * L) +
      ρ ^ 2 * (N + 1) * ((d + 2) ^ L + 1) * BW +
      (1 + (d : ℝ)⁻¹) * (2 * (d : ℝ) ^ L * (28 * ε ^ 2 + 17 * ρ * (D + 1))) ≤
        1 + (125 + 68 * C) * ε := by
  have h0 := h.eps_pos
  have hε := h.eps_le
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < (d : ℝ)⁻¹ := by positivity
  have hb : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hρ0 : 0 < ρ := by rw [h.rho_eq]; positivity
  have t1 : ρ ≤ ε := by rw [h.rho_eq]; exact pow_le_eps h0 hε (by norm_num)
  have t2 : (1 + (d : ℝ)⁻¹) / (1 + α) ≤ 1 + 2 * ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [h.inv_pow_le, mul_nonneg h0.le hα0]
  have hn0 : 0 ≤ ρ * ((N : ℝ) + 1) := by positivity
  have t3 : ρ ^ 2 * (N + 1) * ((1 + (d : ℝ)⁻¹) * L) ≤ 3 * ε := by
    calc ρ ^ 2 * (N + 1) * ((1 + (d : ℝ)⁻¹) * L)
        = ε ^ 14 * ((ρ * (N + 1)) * ((1 + (d : ℝ)⁻¹) * L)) := by rw [← h.rho_eq]; ring
      _ ≤ ε ^ 14 * ((2 / ε) * ((3 / 2) * (1 / ε))) := by
          gcongr
          · exact h.N_le
          · linarith
          · exact h.L_le
      _ = 3 * ε ^ 12 := by field_simp
      _ ≤ 3 * ε := by linarith [pow_le_eps h0 hε (k := 12) (by norm_num)]
  have hB0 : 0 ≤ (17 * C + 8) / ε ^ 9 := by positivity
  have hK : ((d : ℝ) + 2) ^ L + 1 ≤ 2 / ε ^ 2 := by
    have h2 : 1 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [pow_le_eps h0 hε (k := 2) (by norm_num)]
    have h3 : 2 / ε ^ 2 = 1 / ε ^ 2 + 1 / ε ^ 2 := by ring
    rw [h3]; linarith [h.ball_le]
  have t4 : ρ ^ 2 * (N + 1) * ((d + 2) ^ L + 1) * BW ≤ (68 * C + 32) * ε := by
    calc ρ ^ 2 * (N + 1) * ((d + 2) ^ L + 1) * BW
        ≤ ρ ^ 2 * (N + 1) * ((d + 2) ^ L + 1) * ((17 * C + 8) / ε ^ 9) :=
          mul_le_mul_of_nonneg_left hBW (by positivity)
      _ = ε ^ 14 * ((ρ * (N + 1)) * (((d + 2) ^ L + 1) * ((17 * C + 8) / ε ^ 9))) := by
          rw [← h.rho_eq]; ring
      _ ≤ ε ^ 14 * ((2 / ε) * ((2 / ε ^ 2) * ((17 * C + 8) / ε ^ 9))) := by
          gcongr
          exact h.N_le
      _ = (68 * C + 32) * ε ^ 2 := by field_simp; ring
      _ ≤ (68 * C + 32) * ε := mul_le_mul_of_nonneg_left
          (pow_le_eps h0 hε (by norm_num)) (by positivity)
  have t5 : (1 + (d : ℝ)⁻¹) * (2 * (d : ℝ) ^ L * (28 * ε ^ 2 + 17 * ρ * (D + 1))) ≤ 87 * ε := by
    have h2 : 28 * ε ^ 2 + 17 * ρ * ((D : ℝ) + 1) ≤ 29 * ε ^ 2 := by
      have := h.field_le
      have h3 : 0 ≤ ε ^ 2 := sq_nonneg ε
      linarith
    calc (1 + (d : ℝ)⁻¹) * (2 * (d : ℝ) ^ L * (28 * ε ^ 2 + 17 * ρ * (D + 1)))
        ≤ (3 / 2) * (2 * (1 / ε) * (29 * ε ^ 2)) := by
          gcongr
          · linarith
          · exact h.pow_le
      _ = 87 * ε := by field_simp; ring
  nlinarith

/-- The sensitivities and the exponential parameter `κ / ε ^ 2`. -/
theorem Scale.exponent (h : Scale d ε ρ N D L) {C κ Q : ℝ} (hC : 0 ≤ C) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (hκ : κ * (557056 * C) ≤ 1) (hQ : Q ≤ C * (17 / ε)) :
    κ / ε ^ 2 * (16 * (ρ * (N + 1)) * (ε ^ 8 * (2 * (D + 1)))) ≤ 1 ∧
    -(κ / ε ^ 2 * ε) + (κ / ε ^ 2) ^ 2 * ρ *
      ((16 * (ρ * (N + 1))) ^ 2 * ((2 * ((D : ℝ) + 1)) ^ 2 * Q)) ≤ -(κ / 2 / ε) := by
  have h0 := h.eps_pos
  have hε := h.eps_le
  have hρ0 : 0 < ρ := by rw [h.rho_eq]; positivity
  constructor
  · calc κ / ε ^ 2 * (16 * (ρ * (N + 1)) * (ε ^ 8 * (2 * (D + 1))))
        ≤ 1 / ε ^ 2 * (16 * (2 / ε) * (ε ^ 8 * (2 * (2 / ε ^ 4)))) := by
          gcongr
          · exact h.N_le
          · exact h.D_le
      _ = 128 * ε := by field_simp; ring
      _ ≤ 1 := by linarith
  · have h1 : (κ / ε ^ 2) ^ 2 * ρ * ((16 * (ρ * (N + 1))) ^ 2 * ((2 * ((D : ℝ) + 1)) ^ 2 * Q)) ≤
        (κ / ε ^ 2) ^ 2 * ρ * ((16 * (2 / ε)) ^ 2 * ((2 * (2 / ε ^ 4)) ^ 2 * (C * (17 / ε)))) := by
      have h2 := h.N_le
      have h3 := h.D_le
      have hp : 0 ≤ C * (17 / ε) := by positivity
      have a1 : (2 * ((D : ℝ) + 1)) ^ 2 * Q ≤ (2 * (2 / ε ^ 4)) ^ 2 * (C * (17 / ε)) :=
        (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right (by gcongr) hp)
      have a2 : (16 * (ρ * ((N : ℝ) + 1))) ^ 2 ≤ (16 * (2 / ε)) ^ 2 := by gcongr
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left a1 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right a2 (by positivity))
    have h2 : (κ / ε ^ 2) ^ 2 * ρ * ((16 * (2 / ε)) ^ 2 * ((2 * (2 / ε ^ 4)) ^ 2 * (C * (17 / ε)))) =
        κ * (κ * (557056 * C)) / 2 / ε := by rw [h.rho_eq]; field_simp; ring
    have h3 : κ * (κ * (557056 * C)) / 2 / ε ≤ κ / 2 / ε := by
      have := mul_le_mul_of_nonneg_left hκ hκ0.le
      gcongr; linarith
    have h4 : κ / ε ^ 2 * ε = κ / 2 / ε + κ / 2 / ε := by field_simp; ring
    rw [h4]; linarith

/-- The total weight of the bad nodes. -/
theorem Scale.bad_le (h : Scale d ε ρ N D L) {C : ℝ} (hC : 0 ≤ C) (hd : (d : ℝ) ≤ 1 / ε) :
    C * (1 + Real.log (N + 1)) / ε ^ 8 + (2 * (D + 1)) * (d + 1) / (ε ^ 3 / 16) ≤ (17 * C + 8) / ε ^ 9 := by
  have h0 := h.eps_pos
  have hε := h.eps_le
  have h1 : C * (1 + Real.log (N + 1)) / ε ^ 8 ≤ C * (17 / ε) / ε ^ 8 := by
    gcongr; exact h.log_le
  have h2 : (d : ℝ) + 1 ≤ 2 / ε := by
    have h3 : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
    have h4 : 2 / ε = 1 / ε + 1 / ε := by ring
    rw [h4]; linarith
  have h5 : (2 * ((D : ℝ) + 1)) * (d + 1) / (ε ^ 3 / 16) ≤ (2 * (2 / ε ^ 4)) * (2 / ε) / (ε ^ 3 / 16) := by
    gcongr; exact h.D_le
  have h6 : (2 * (2 / ε ^ 4)) * (2 / ε) / (ε ^ 3 / 16) = 128 * ε / ε ^ 9 := by field_simp; ring
  have h7 : C * (17 / ε) / ε ^ 8 = 17 * C / ε ^ 9 := by field_simp
  have h8 : 128 * ε / ε ^ 9 ≤ 8 / ε ^ 9 := by
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [add_div]; linarith

/-- The exponential is below every power. -/
theorem exp_small {c : ℝ} (hc : 0 < c) (n : ℕ) (h0 : 0 < ε) :
    Real.exp (-(c / ε)) ≤ n.factorial * (1 / c) ^ n * ε ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (c / ε) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  simp only [div_pow, one_pow]
  field_simp

/-- **The exceptional probability** is below the given power of the density. -/
theorem exists_small {κ : ℝ} (hκ : 0 < κ) (M : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 128 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Real.exp (-(κ / 2 / ε)) + 2 * Real.exp (-(1 / ε)) / ε ≤ (ε ^ 14) ^ M := by
  set n := 14 * M + 1 with hn
  set A : ℝ := n.factorial * (1 / (κ / 2)) ^ n with hA
  set A' : ℝ := 2 * ((n + 1).factorial * (1 / 1) ^ (n + 1)) with hA'
  have hA0 : 0 < A := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  have hA'0 : 0 < A' := by
    have : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    positivity
  refine ⟨min (1 / 128) (1 / (A + A')), by positivity, min_le_left _ _, fun ε h0 h1 => ?_⟩
  have h2 : ε * (A + A') ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact h1.trans (min_le_right _ _)
  have h3 := exp_small (ε := ε) (by positivity : 0 < κ / 2) n h0
  have h4 := exp_small (ε := ε) one_pos (n + 1) h0
  have h5 : 2 * Real.exp (-(1 / ε)) / ε ≤ A' * ε ^ n := by
    rw [div_le_iff₀ h0, hA']
    calc 2 * Real.exp (-(1 / ε)) ≤ 2 * ((n + 1).factorial * (1 / 1) ^ (n + 1) * ε ^ (n + 1)) := by
          linarith
      _ = _ := by rw [pow_succ ε]; ring
  have h6 : ε ^ n = (ε ^ 14) ^ M * ε := by rw [hn, pow_succ, pow_mul]
  have h7 : 0 ≤ (ε ^ 14) ^ M := by positivity
  calc _ ≤ A * ε ^ n + A' * ε ^ n := add_le_add h3 h5
    _ = (ε ^ 14) ^ M * (ε * (A + A')) := by rw [h6]; ring
    _ ≤ (ε ^ 14) ^ M * 1 := mul_le_mul_of_nonneg_left h2 h7
    _ = _ := mul_one _

end CriticalMixing.IsingUpper.Influence
