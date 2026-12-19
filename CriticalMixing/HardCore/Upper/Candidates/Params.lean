import CriticalMixing.HardCore.Upper.Setup
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# The parameters of the local test

`exists_small`: the time is smaller than any fixed power of `δ`. The other statements give the sizes of
the depth `R` and of the length `K`, and bound the error terms of Lemma 8.1.
-/

noncomputable section

set_option maxRecDepth 4096

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

/-- `δ` is small, and `t` is below any power of `δ`. -/
theorem exists_small (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ T < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ T → 0 < del t ∧ del t ≤ ε ∧ t ≤ del t ^ A := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * A)).eventually
    (ge_mem_nhds (show (0 : ℝ) < Real.exp (-1) by positivity))
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 / ε + 2 ≤ x := Filter.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (h1.and h2)
  have hX2 : 1 / ε + 2 ≤ X := (hX X le_rfl).2
  have hε' : 0 < 1 / ε := by positivity
  refine ⟨Real.exp (1 - X), Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith, ?_⟩
  intro t ht htT
  have hlog : X ≤ 1 - Real.log t := by
    have := Real.log_le_log ht htT
    rw [Real.log_exp] at this
    linarith
  set x := 1 - Real.log t with hx
  obtain ⟨h3, h4⟩ := hX x hlog
  have hxpos : 0 < x := by linarith
  have hdel : del t = (x ^ 2)⁻¹ := rfl
  refine ⟨by rw [hdel]; positivity, ?_, ?_⟩
  · rw [hdel, inv_le_comm₀ (by positivity) hε]
    have : ε⁻¹ ≤ x := by rw [← one_div]; linarith
    nlinarith
  · have ht' : t = Real.exp (1 - x) := by rw [hx]; simp [Real.exp_log ht]
    rw [hdel, inv_pow, ← pow_mul, le_inv_comm₀ ht (by positivity), ht', ← Real.exp_neg]
    have h5 : x ^ (2 * A) * Real.exp (-x) * Real.exp x ≤ Real.exp (-1) * Real.exp x :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at h5
    simp only [neg_add_cancel, Real.exp_zero, mul_one] at h5
    calc x ^ (2 * A) ≤ _ := h5
      _ = _ := by ring_nf

variable {d : ℕ} {t : ℝ}

/-- The size of the depth `R`. -/
theorem RB_bounds (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t < 1) (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) :
    2 ≤ RB d t ∧ 1 ≤ del t ^ 8 * (d : ℝ) ^ (RB d t - 1) ∧ del t ^ 12 * (d : ℝ) ^ RB d t ≤ 1 ∧
      del t ^ 12 * (RB d t : ℝ) ≤ 1 ∧ del t ^ 2 * (d : ℝ) ≤ 1 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hinv : 1 < (del t)⁻¹ := (one_lt_inv₀ h0).2 h1
  set L := Real.logb d ((del t)⁻¹ ^ 8) with hL
  have hLpos : 0 < L := Real.logb_pos hd1 (one_lt_pow₀ hinv (by norm_num))
  have hLpow : (d : ℝ) ^ L = (del t)⁻¹ ^ 8 :=
    Real.rpow_logb (by linarith) hd1.ne' (by positivity)
  have hR : RB d t = 1 + ⌈L⌉₊ := rfl
  have hceil : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.2 hLpos
  have e2 : del t ^ 2 * (d : ℝ) ≤ 1 := by
    calc del t ^ 2 * (d : ℝ) ≤ del t ^ 2 * (del t)⁻¹ ^ 2 := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
  have e8 : del t ^ 8 * (del t)⁻¹ ^ 8 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
  have e3 : del t ^ 12 * (d : ℝ) ^ RB d t ≤ 1 := by
    have h2 : (d : ℝ) ^ ⌈L⌉₊ ≤ d * (del t)⁻¹ ^ 8 := by
      rw [← hLpow, ← Real.rpow_natCast, mul_comm, ← Real.rpow_add_one (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hd1.le (Nat.ceil_lt_add_one hLpos.le).le
    calc del t ^ 12 * (d : ℝ) ^ RB d t
        = del t ^ 2 * d * (del t ^ 2 * del t ^ 8 * (d : ℝ) ^ ⌈L⌉₊) := by
          rw [hR, pow_add, pow_one]; ring
      _ ≤ del t ^ 2 * d * (del t ^ 2 * del t ^ 8 * (d * (del t)⁻¹ ^ 8)) := by gcongr
      _ = del t ^ 2 * d * (del t ^ 2 * d * (del t ^ 8 * (del t)⁻¹ ^ 8)) := by ring
      _ = (del t ^ 2 * d) * (del t ^ 2 * d) := by rw [e8, mul_one]
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  refine ⟨by omega, ?_, e3, ?_, e2⟩
  · rw [← e8, hR, Nat.add_sub_cancel_left, ← hLpow, ← Real.rpow_natCast (d : ℝ)]
    gcongr
    · exact hd1.le
    · exact Nat.le_ceil L
  · refine le_trans ?_ e3
    gcongr
    exact_mod_cast (Nat.lt_pow_self (by omega : 1 < d)).le

/-- The size of the length `K`. -/
theorem KB_bounds (h0 : 0 < del t) (h1 : del t < 1) :
    1 ≤ del t ^ 100 * (KB t : ℝ) ∧ del t ^ 100 * (KB t : ℝ) ≤ 2 := by
  have e : del t ^ 100 * (del t)⁻¹ ^ 100 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow]
  have h2 : (del t)⁻¹ ^ 100 ≤ KB t := Nat.le_ceil _
  have h3 : (KB t : ℝ) < (del t)⁻¹ ^ 100 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : del t ^ 100 ≤ 1 := pow_le_one₀ h0.le h1.le
  constructor
  · rw [← e]; gcongr
  · calc del t ^ 100 * (KB t : ℝ) ≤ del t ^ 100 * ((del t)⁻¹ ^ 100 + 1) := by gcongr
      _ = 1 + del t ^ 100 := by rw [mul_add, e, mul_one]
      _ ≤ 2 := by linarith

/-- The comparison depth. -/
def kB (d : ℕ) (t : ℝ) : ℕ := KB t - (8 * RB d t + 8)

/-- The bound for the discrepancy of the log activities. -/
def gB (t : ℝ) : ℝ := 2 * del t ^ 160 + 2 * rt t

/-- The comparison depth is of order `K`. -/
theorem kB_bounds (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) :
    kB d t + (8 * RB d t + 8) = KB t ∧ 1 ≤ kB d t ∧ 1 / √(kB d t : ℝ) ≤ 2 * del t ^ 50 ∧
      del t ^ 100 * (kB d t : ℝ) ≤ 2 := by
  obtain ⟨hR2, -, -, hR, -⟩ := RB_bounds hd h0 (by linarith) hd'
  obtain ⟨hK1, hK2⟩ := KB_bounds h0 (by linarith : del t < 1)
  have hpos : 0 < del t ^ 100 := by positivity
  have hsmall : del t ^ 100 * ((8 * RB d t + 8 : ℕ) : ℝ) ≤ 1 / 4 := by
    have h2 : (2 : ℝ) ≤ RB d t := by exact_mod_cast hR2
    have h3 : del t ^ 88 ≤ 1 / 100 := by
      calc del t ^ 88 ≤ del t ^ 2 :=
            pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
        _ ≤ (1 / 10) ^ 2 := by gcongr
        _ = 1 / 100 := by norm_num
    push_cast
    calc del t ^ 100 * (8 * (RB d t : ℝ) + 8) ≤ del t ^ 100 * (12 * (RB d t : ℝ)) := by
          gcongr; linarith
      _ = 12 * del t ^ 88 * (del t ^ 12 * (RB d t : ℝ)) := by ring
      _ ≤ 12 * (1 / 100) * 1 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have hle : 8 * RB d t + 8 ≤ KB t := by
    by_contra hcon
    have : (KB t : ℝ) ≤ ((8 * RB d t + 8 : ℕ) : ℝ) := by exact_mod_cast (not_le.1 hcon).le
    have := mul_le_mul_of_nonneg_left this hpos.le
    linarith
  have hk : kB d t + (8 * RB d t + 8) = KB t := Nat.sub_add_cancel hle
  have hkR : (kB d t : ℝ) + ((8 * RB d t + 8 : ℕ) : ℝ) = KB t := by exact_mod_cast hk
  have hlow : 1 / 4 ≤ del t ^ 100 * (kB d t : ℝ) := by
    have : del t ^ 100 * (kB d t : ℝ) + del t ^ 100 * ((8 * RB d t + 8 : ℕ) : ℝ) =
      del t ^ 100 * KB t := by rw [← mul_add, hkR]
    linarith
  have hkpos : (0 : ℝ) < kB d t := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hcon)
    linarith
  refine ⟨hk, by exact_mod_cast hkpos, ?_, ?_⟩
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hkpos)]
    have h5 : (1 / 2 : ℝ) ≤ √(del t ^ 100 * (kB d t : ℝ)) := Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.sqrt_mul hpos.le, show del t ^ 100 = (del t ^ 50) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h5
    linarith
  · have : (0 : ℝ) ≤ ((8 * RB d t + 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    refine le_trans ?_ hK2
    gcongr
    linarith

/-- The error from the activities. -/
theorem gB_bounds (h0 : 0 < del t) (h1 : del t ≤ 1 / 10) (ht : 0 < t) (ht' : t ≤ del t ^ 160) :
    0 ≤ gB t ∧ rt t ≤ del t ^ 160 ∧ gB t ≤ 4 * del t ^ 160 := by
  have h2 : rt t ≤ del t ^ 160 := by
    have : t * del t ≤ t * 1 := by gcongr; linarith
    unfold rt; linarith
  have h3 : 0 ≤ rt t := by unfold rt; positivity
  unfold gB
  exact ⟨by positivity, h2, by linarith⟩

/-- No proposal of at most `8 R + 8` steps can fail at tolerance `2 δ ^ 220`. -/
theorem tolerance_lt (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) :
    2 * del t ^ 220 * (d : ℝ) ^ (8 * RB d t + 8) < 1 := by
  obtain ⟨-, -, hR, -, hd2⟩ := RB_bounds hd h0 (by linarith) hd'
  calc 2 * del t ^ 220 * (d : ℝ) ^ (8 * RB d t + 8)
      = 2 * del t ^ 108 * ((del t ^ 12 * (d : ℝ) ^ RB d t) ^ 8 * (del t ^ 2 * (d : ℝ)) ^ 8) := by
        ring
    _ ≤ 2 * del t ^ 1 * (1 ^ 8 * 1 ^ 8) := by
        gcongr 2 * ?_ * (?_ ^ 8 * ?_ ^ 8)
        exact pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    _ < 1 := by linarith

/-- The error of the comparison at the first `R + 2` levels of the query. -/
theorem loss_error (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) (ht : 0 < t) (ht' : t ≤ del t ^ 160) {x : ℝ}
    (hx : x ≤ (d : ℝ) ^ (2 * RB d t + 3) * (2 * del t ^ 220)) :
    1 / √(kB d t : ℝ) + kB d t * gB t + √x ≤ 12 * del t ^ 50 := by
  obtain ⟨-, -, hR, -, hd2⟩ := RB_bounds hd h0 (by linarith) hd'
  obtain ⟨-, -, hk1, hk2⟩ := kB_bounds hd h0 h1 hd'
  obtain ⟨-, -, hg⟩ := gB_bounds h0 h1 ht ht'
  have e1 : (kB d t : ℝ) * gB t ≤ 8 * del t ^ 50 := by
    calc (kB d t : ℝ) * gB t ≤ kB d t * (4 * del t ^ 160) := by gcongr
      _ = 4 * del t ^ 60 * (del t ^ 100 * kB d t) := by ring
      _ ≤ 4 * del t ^ 50 * 2 := by
          have h3 : del t ^ 60 ≤ del t ^ 50 :=
            pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
          exact mul_le_mul (by linarith) hk2
            (mul_nonneg (pow_nonneg h0.le _) (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (pow_nonneg h0.le _))
      _ = 8 * del t ^ 50 := by ring
  have e2 : √x ≤ 2 * del t ^ 50 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hx.trans ?_
    calc (d : ℝ) ^ (2 * RB d t + 3) * (2 * del t ^ 220)
        = 2 * del t ^ 190 * ((del t ^ 12 * (d : ℝ) ^ RB d t) ^ 2 * (del t ^ 2 * (d : ℝ)) ^ 3) := by
          ring
      _ ≤ 2 * del t ^ 100 * (1 ^ 2 * 1 ^ 3) := by
          gcongr 2 * ?_ * (?_ ^ 2 * ?_ ^ 3)
          exact pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
      _ ≤ (2 * del t ^ 50) ^ 2 := by
          have : 0 ≤ del t ^ 100 := by positivity
          nlinarith
  linarith

/-- The error of the comparison at a candidate. -/
theorem mean_error (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) (ht : 0 < t) (ht' : t ≤ del t ^ 160) {x : ℝ}
    (hx : x ≤ 1 / (d : ℝ) ^ RB d t + RB d t * ((d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220))) :
    1 / √(kB d t : ℝ) + kB d t * gB t + √x ≤ 12 * del t ^ 4 := by
  obtain ⟨hR2, hR1, hR, hR', hd2⟩ := RB_bounds hd h0 (by linarith) hd'
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 := loss_error hd h0 h1 hd' ht ht' (x := 0) (by positivity)
  rw [Real.sqrt_zero, add_zero] at h2
  have h3 : del t ^ 50 ≤ del t ^ 4 / 12 := by
    calc del t ^ 50 ≤ del t ^ 6 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
      _ = del t ^ 4 * del t ^ 2 := by ring
      _ ≤ del t ^ 4 * (1 / 10) ^ 2 := by gcongr
      _ ≤ del t ^ 4 / 12 := by nlinarith [pow_pos h0 4]
  have e0 : 1 / (d : ℝ) ^ RB d t ≤ del t ^ 8 := by
    rw [div_le_iff₀ (by positivity)]
    refine hR1.trans ?_
    gcongr
    · linarith
    · omega
  have e2 : √x ≤ 2 * del t ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hx.trans ?_
    have e3 : RB d t * ((d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220)) ≤ 2 * del t ^ 8 := by
      calc RB d t * ((d : ℝ) ^ (2 * RB d t + 1) * (2 * del t ^ 220))
          = 2 * del t ^ 182 * ((del t ^ 12 * RB d t) * (del t ^ 12 * (d : ℝ) ^ RB d t) ^ 2 *
              (del t ^ 2 * (d : ℝ))) := by ring
        _ ≤ 2 * del t ^ 8 * (1 * 1 ^ 2 * 1) := by
            gcongr 2 * ?_ * (?_ * ?_ ^ 2 * ?_)
            exact pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
        _ = 2 * del t ^ 8 := by ring
    have : (2 * del t ^ 4) ^ 2 = 4 * del t ^ 8 := by ring
    have : 0 ≤ del t ^ 8 := by positivity
    linarith
  have h4 : 0 ≤ del t ^ 4 := by positivity
  linarith

end CriticalMixing.HardCoreUpper.Candidates
