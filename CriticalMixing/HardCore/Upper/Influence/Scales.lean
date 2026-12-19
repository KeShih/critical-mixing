import CriticalMixing.HardCore.Upper.Setup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The scales `δ = del t`, `r = rt t`, `m`, `α`, `K`, `h₀`, `J₀`, `l₀`

For `0 < t ≤ 1` we have `0 < δ ≤ 1`. The general comparisons are

* `del_inv_pow_le`: `δ⁻¹ ^ A ≤ C t ^ (-γ)` for every `A` and `γ > 0`, on all of `(0, 1]`;
* `del_inv_pow_le'`: the case `γ = 1/100`;
* `rpow_mul_del_inv_pow_le`: `t ^ γ δ⁻¹ ^ A ≤ ε` for small `t`;
* `mul_del_inv_pow_le`: `t δ⁻¹ ^ A ≤ ε` for small `t`;
* `exp_neg_div_del_le`: `exp (-c / δ) ≤ C δ ^ A`;
* `del_le_of_small`: `δ ≤ ε` for small `t`.

The rest are bounds for the integer parameters of `Setup.lean`. "For small `t`" is always
`∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → _`.
-/

noncomputable section

set_option maxRecDepth 16384

namespace CriticalMixing.HardCoreUpper

variable {t : ℝ}

/-! ## The scale `δ` -/

theorem one_le_logT (h0 : 0 < t) (h1 : t ≤ 1) : 1 ≤ 1 - Real.log t := by
  have := Real.log_nonpos h0.le h1
  linarith

theorem del_inv (t : ℝ) : (del t)⁻¹ = (1 - Real.log t) ^ 2 := by rw [del, inv_inv]

theorem del_pos (h0 : 0 < t) (h1 : t ≤ 1) : 0 < del t := by
  have := one_le_logT h0 h1
  unfold del
  positivity

theorem one_le_del_inv (h0 : 0 < t) (h1 : t ≤ 1) : 1 ≤ (del t)⁻¹ := by
  rw [del_inv]
  exact one_le_pow₀ (one_le_logT h0 h1)

theorem del_le_one (h0 : 0 < t) (h1 : t ≤ 1) : del t ≤ 1 := by
  have := inv_le_one_of_one_le₀ (one_le_del_inv h0 h1)
  rwa [inv_inv] at this

theorem del_pow_le_one (h0 : 0 < t) (h1 : t ≤ 1) (A : ℕ) : del t ^ A ≤ 1 :=
  pow_le_one₀ (del_pos h0 h1).le (del_le_one h0 h1)

theorem del_pow_le_del_pow (h0 : 0 < t) (h1 : t ≤ 1) {A B : ℕ} (h : A ≤ B) :
    del t ^ B ≤ del t ^ A := pow_le_pow_of_le_one (del_pos h0 h1).le (del_le_one h0 h1) h

/-- Two statements for small `t` hold together for small `t`. -/
theorem small_and {P Q : ℝ → Prop} (hP : ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → P t)
    (hQ : ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → Q t) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → P t ∧ Q t := by
  obtain ⟨T, h1, h2, h3⟩ := hP
  obtain ⟨T', h1', h2', h3'⟩ := hQ
  exact ⟨min T T', lt_min h1 h1', (min_le_left _ _).trans h2, fun t ht htT =>
    ⟨h3 t ht (htT.trans (min_le_left _ _)), h3' t ht (htT.trans (min_le_right _ _))⟩⟩

theorem del_le_of_small {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → del t ≤ ε := by
  refine ⟨Real.exp (-ε⁻¹), Real.exp_pos _, ?_, fun t h0 hT => ?_⟩
  · rw [Real.exp_le_one_iff]
    have := inv_pos.2 hε
    linarith
  · have h1 : Real.log t ≤ -ε⁻¹ := by
      have := Real.log_le_log h0 hT
      rwa [Real.log_exp] at this
    have h2 : 0 < ε⁻¹ := inv_pos.2 hε
    have h3 : ε⁻¹ ≤ (1 - Real.log t) ^ 2 := by nlinarith
    unfold del
    exact inv_le_of_inv_le₀ hε h3

/-- Every power of `δ⁻¹` is at most a constant times `t ^ (-γ)`. -/
theorem del_inv_pow_le (A : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 → (del t)⁻¹ ^ A ≤ C * t ^ (-γ) := by
  set κ : ℝ := min 1 (γ / (2 * A + 1)) with hκ
  have hA : (0 : ℝ) < 2 * A + 1 := by positivity
  have hκ0 : 0 < κ := lt_min one_pos (div_pos hγ hA)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (2 * A) ≤ γ := by
    have h1 : κ * (2 * A + 1) ≤ γ := by
      calc κ * (2 * A + 1) ≤ γ / (2 * A + 1) * (2 * A + 1) := by gcongr; exact min_le_right _ _
        _ = γ := div_mul_cancel₀ _ hA.ne'
    nlinarith
  refine ⟨κ⁻¹ ^ (2 * A), by positivity, fun t h0 h1 => ?_⟩
  set x : ℝ := -Real.log t with hx
  have hx0 : 0 ≤ x := by have := Real.log_nonpos h0.le h1; linarith
  have e1 : 1 + x ≤ κ⁻¹ * Real.exp (κ * x) := by
    rw [le_inv_mul_iff₀ hκ0]
    have := Real.add_one_le_exp (κ * x)
    nlinarith
  have e2 : t ^ (-γ) = Real.exp (γ * x) := by
    rw [Real.rpow_def_of_pos h0, hx]; congr 1; ring
  rw [del_inv, ← pow_mul, e2, show 1 - Real.log t = 1 + x by rw [hx]; ring]
  calc (1 + x) ^ (2 * A) ≤ (κ⁻¹ * Real.exp (κ * x)) ^ (2 * A) := by gcongr
    _ = κ⁻¹ ^ (2 * A) * Real.exp (κ * (2 * A) * x) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    _ ≤ κ⁻¹ ^ (2 * A) * Real.exp (γ * x) := by gcongr

theorem del_inv_pow_le' (A : ℕ) :
    ∃ C T, 0 < C ∧ 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T →
      (del t)⁻¹ ^ A ≤ C * t ^ (-(1 / 100) : ℝ) := by
  obtain ⟨C, hC, h⟩ := del_inv_pow_le A (show (0 : ℝ) < 1 / 100 by norm_num)
  exact ⟨C, 1, hC, one_pos, le_rfl, h⟩

/-- Powers of `t` beat powers of `δ⁻¹`. -/
theorem rpow_mul_del_inv_pow_le (A : ℕ) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → t ^ γ * (del t)⁻¹ ^ A ≤ ε := by
  obtain ⟨C, hC, h⟩ := del_inv_pow_le A (half_pos hγ)
  refine ⟨min 1 ((ε / C) ^ (2 / γ)), lt_min one_pos (by positivity), min_le_left _ _,
    fun t h0 hT => ?_⟩
  have h1 : t ≤ 1 := hT.trans (min_le_left _ _)
  have h2 : t ^ (γ / 2) ≤ ε / C := by
    calc t ^ (γ / 2) ≤ ((ε / C) ^ (2 / γ)) ^ (γ / 2) :=
          Real.rpow_le_rpow h0.le (hT.trans (min_le_right _ _)) (by positivity)
      _ = ε / C := by
          rw [← Real.rpow_mul (by positivity)]
          rw [show 2 / γ * (γ / 2) = 1 by field_simp, Real.rpow_one]
  calc t ^ γ * (del t)⁻¹ ^ A ≤ t ^ γ * (C * t ^ (-(γ / 2))) := by gcongr; exact h t h0 h1
    _ = C * t ^ (γ / 2) := by
        rw [mul_left_comm, ← Real.rpow_add h0]; congr 2; ring
    _ ≤ C * (ε / C) := by gcongr
    _ = ε := by field_simp

theorem mul_del_inv_pow_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → t * (del t)⁻¹ ^ A ≤ ε := by
  simpa only [Real.rpow_one] using rpow_mul_del_inv_pow_le A one_pos hε

/-- The same bound with the powers of `δ` on the right. -/
theorem le_mul_del_pow (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → t ≤ ε * del t ^ A := by
  obtain ⟨T, h1, h2, h3⟩ := mul_del_inv_pow_le A hε
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have := h3 t h0 hT
  have hd := del_pos h0 (hT.trans h2)
  rwa [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this

/-- `exp (-c / δ)` is smaller than any power of `δ`. -/
theorem exp_neg_div_del_le (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 → Real.exp (-(c / del t)) ≤ C * del t ^ A := by
  refine ⟨(A.factorial : ℝ) / c ^ A, by positivity, fun t h0 h1 => ?_⟩
  have hd := del_pos h0 h1
  have h := Real.pow_div_factorial_le_exp (c / del t) (by positivity) A
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [div_pow]
  field_simp

/-! ## The report parameter -/

theorem rt_pos (h0 : 0 < t) (h1 : t ≤ 1) : 0 < rt t := mul_pos h0 (del_pos h0 h1)

theorem rt_le_self (h0 : 0 < t) (h1 : t ≤ 1) : rt t ≤ t :=
  mul_le_of_le_one_right h0.le (del_le_one h0 h1)

theorem rt_le_one (h0 : 0 < t) (h1 : t ≤ 1) : rt t ≤ 1 := (rt_le_self h0 h1).trans h1

theorem one_div_rt (t : ℝ) : 1 / rt t = (del t)⁻¹ / t := by
  rw [rt, one_div, mul_inv, mul_comm, div_eq_mul_inv]

/-! ## The factor `a` -/

theorem one_le_aa {d : ℕ} (hd : 2 ≤ d) : 1 ≤ aa d := by
  have : (0 : ℝ) < d := by positivity
  rw [aa, le_div_iff₀ this]; linarith

theorem aa_le {d : ℕ} (hd : 2 ≤ d) : aa d ≤ 3 / 2 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [aa, div_le_iff₀ (by linarith)]; linarith

/-! ## Block length -/

theorem mB_le (h0 : 0 < t) (h1 : t ≤ 1) : (mB t : ℝ) ≤ del t ^ 1000 / t :=
  Nat.floor_le (div_nonneg (pow_nonneg (del_pos h0 h1).le _) h0.le)

theorem lt_mB (t : ℝ) : del t ^ 1000 / t - 1 < mB t := Nat.sub_one_lt_floor _

theorem al_nonneg (h0 : 0 < t) : 0 ≤ al t := mul_nonneg h0.le (Nat.cast_nonneg _)

theorem al_le (h0 : 0 < t) (h1 : t ≤ 1) : al t ≤ del t ^ 1000 := by
  have := mul_le_mul_of_nonneg_left (mB_le h0 h1) h0.le
  rwa [mul_div_cancel₀ _ h0.ne'] at this

theorem lt_al (h0 : 0 < t) : del t ^ 1000 - t < al t := by
  have := mul_lt_mul_of_pos_left (lt_mB t) h0
  rwa [mul_sub, mul_div_cancel₀ _ h0.ne', mul_one] at this

theorem al_le_one (h0 : 0 < t) (h1 : t ≤ 1) : al t ≤ 1 :=
  (al_le h0 h1).trans (del_pow_le_one h0 h1 _)

theorem al_ge : ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → del t ^ 1000 / 2 ≤ al t := by
  obtain ⟨T, h1, h2, h3⟩ := le_mul_del_pow 1000 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have := h3 t h0 hT
  have := lt_al h0
  linarith

/-- Everything of order `t` is negligible against `α`, up to any power of `δ`. -/
theorem mul_le_al (A : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → C * t * (del t)⁻¹ ^ A ≤ al t := by
  obtain ⟨T, h1, h2, h3⟩ := small_and al_ge
    (mul_del_inv_pow_le (A + 1000) (show (0 : ℝ) < 1 / (2 * C) by positivity))
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  obtain ⟨h4, h5⟩ := h3 t h0 hT
  have hd := del_pos h0 (hT.trans h2)
  refine le_trans ?_ h4
  have h6 : C * t * (del t)⁻¹ ^ A = C * (t * (del t)⁻¹ ^ (A + 1000)) * del t ^ 1000 := by
    rw [pow_add, inv_pow, inv_pow]; field_simp
  rw [h6]
  calc C * (t * (del t)⁻¹ ^ (A + 1000)) * del t ^ 1000
      ≤ C * (1 / (2 * C)) * del t ^ 1000 := by gcongr
    _ = del t ^ 1000 / 2 := by field_simp

theorem mB_pos_of_al (h : 0 < al t) : 0 < mB t := by
  rcases Nat.eq_zero_or_pos (mB t) with h' | h'
  · rw [al, h'] at h; simp at h
  · exact h'

/-- The block length exceeds any power of `δ⁻¹`. -/
theorem le_mB (A : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → C * (del t)⁻¹ ^ A ≤ mB t := by
  obtain ⟨T, h1, h2, h3⟩ := mul_le_al A hC
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have := h3 t h0 hT
  rw [al, show C * t * (del t)⁻¹ ^ A = t * (C * (del t)⁻¹ ^ A) by ring] at this
  exact le_of_mul_le_mul_left this h0

/-! ## The comparison depth, the first position and the block spacing -/

theorem le_KB (t : ℝ) : (del t)⁻¹ ^ 100 ≤ KB t := Nat.le_ceil _

theorem KB_le (h0 : 0 < t) (h1 : t ≤ 1) : (KB t : ℝ) ≤ 2 * (del t)⁻¹ ^ 100 := by
  have h := one_le_pow₀ (one_le_del_inv h0 h1) (n := 100)
  have := Nat.ceil_lt_add_one (show 0 ≤ (del t)⁻¹ ^ 100 by linarith)
  unfold KB
  linarith

theorem le_jB (t : ℝ) : del t * mB t ≤ jB t := Nat.le_ceil _

theorem jB_lt (h0 : 0 < t) (h1 : t ≤ 1) : (jB t : ℝ) < del t * mB t + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg (del_pos h0 h1).le (Nat.cast_nonneg _))

theorem mB_le_hB (t : ℝ) : mB t ≤ hB t := by unfold hB; omega

theorem hB_pos (t : ℝ) : 0 < hB t := by unfold hB; omega

/-- `t h₀ = α (1 + o(δ ^ A))`. -/
theorem t_mul_hB_le (A : ℕ) :
    ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T → t * hB t ≤ al t * (1 + del t ^ A) := by
  obtain ⟨T, h1, h2, h3⟩ := mul_le_al (A + 100) (show (0 : ℝ) < 5 by norm_num)
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have h4 := h3 t h0 hT
  have ht1 := hT.trans h2
  have hd := del_pos h0 ht1
  have hK := KB_le h0 ht1
  have h5 := one_le_pow₀ (one_le_del_inv h0 ht1) (n := 100)
  have h6 : 5 * t * (del t)⁻¹ ^ 100 ≤ al t * del t ^ A := by
    have := mul_le_mul_of_nonneg_right h4 (pow_nonneg hd.le A)
    refine le_trans (le_of_eq ?_) this
    rw [pow_add]
    have : (del t)⁻¹ ^ A * del t ^ A = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
    calc 5 * t * (del t)⁻¹ ^ 100 = 5 * t * (del t)⁻¹ ^ 100 * ((del t)⁻¹ ^ A * del t ^ A) := by
          rw [this, mul_one]
      _ = _ := by ring
  have h7 : t * hB t = al t + t * (KB t + 3) := by
    unfold hB al; push_cast; ring
  rw [h7, mul_add (al t), mul_one]
  have h8 : t * ((KB t : ℝ) + 3) ≤ 5 * t * (del t)⁻¹ ^ 100 := by
    have : (KB t : ℝ) + 3 ≤ 5 * (del t)⁻¹ ^ 100 := by linarith
    calc t * ((KB t : ℝ) + 3) ≤ t * (5 * (del t)⁻¹ ^ 100) := by gcongr
      _ = _ := by ring
  linarith

/-! ## The number of blocks and of initial levels -/

theorem le_JB (t : ℝ) : 1 / (del t * al t) ≤ JB t := Nat.le_ceil _

theorem one_le_JB (h0 : 0 < t) (h1 : t ≤ 1) (ha : 0 < al t) : 1 ≤ JB t :=
  Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := del_pos h0 h1; positivity)).ne'

theorem JB_le (h0 : 0 < t) (h1 : t ≤ 1) (ha : 0 < al t) : (JB t : ℝ) ≤ 2 / (del t * al t) := by
  have hd := del_pos h0 h1
  have hp : 0 < del t * al t := mul_pos hd ha
  have h2 : 1 ≤ 1 / (del t * al t) := by
    rw [le_div_iff₀ hp, one_mul]
    exact (mul_le_of_le_one_left ha.le (del_le_one h0 h1)).trans (al_le_one h0 h1)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ 1 / (del t * al t) by positivity)
  unfold JB
  calc (⌈1 / (del t * al t)⌉₊ : ℝ) ≤ 1 / (del t * al t) + 1 / (del t * al t) := by linarith
    _ = _ := by ring

theorem lB_le (h0 : 0 < t) (h1 : t ≤ 1) : (lB t : ℝ) ≤ 5 * (del t)⁻¹ ^ 3 := by
  have h := one_le_pow₀ (one_le_del_inv h0 h1) (n := 3)
  have := Nat.ceil_lt_add_one (show 0 ≤ (del t)⁻¹ ^ 3 by linarith)
  unfold lB
  push_cast
  linarith

theorem one_le_lB (t : ℝ) : 1 ≤ lB t := by unfold lB; omega

/-- The number of prefix lengths in `prefSum` is at most a power of `δ⁻¹`. -/
theorem lB_mul_JB_le : ∃ T, 0 < T ∧ T ≤ 1 ∧ ∀ t, 0 < t → t ≤ T →
    (lB t : ℝ) * JB t ≤ 20 * (del t)⁻¹ ^ 1004 := by
  obtain ⟨T, h1, h2, h3⟩ := al_ge
  refine ⟨T, h1, h2, fun t h0 hT => ?_⟩
  have ht1 := hT.trans h2
  have hd := del_pos h0 ht1
  have ha := h3 t h0 hT
  have hp : 0 < del t ^ 1000 := by positivity
  have ha0 : 0 < al t := by linarith
  have hJ : (JB t : ℝ) ≤ 4 * (del t)⁻¹ ^ 1001 := by
    refine (JB_le h0 ht1 ha0).trans ?_
    rw [div_le_iff₀ (by positivity), pow_succ]
    have : (del t)⁻¹ ^ 1000 * del t ^ 1000 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
    calc (2 : ℝ) = 4 * ((del t)⁻¹ ^ 1000 * del t ^ 1000) * ((del t)⁻¹ * del t) / 2 := by
          rw [this, inv_mul_cancel₀ hd.ne']; norm_num
      _ = 4 * ((del t)⁻¹ ^ 1000 * (del t)⁻¹) * (del t * (del t ^ 1000 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hd.le) (by positivity)
  calc (lB t : ℝ) * JB t ≤ 5 * (del t)⁻¹ ^ 3 * (4 * (del t)⁻¹ ^ 1001) :=
        mul_le_mul (lB_le h0 ht1) hJ (by positivity) (by positivity)
    _ = 20 * (del t)⁻¹ ^ 1004 := by
        rw [show 1004 = 3 + 1001 from rfl, pow_add]; ring

end CriticalMixing.HardCoreUpper
