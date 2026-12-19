import CriticalMixing.HardCore.Lower.PairSum
import CriticalMixing.HardCore.Lower.Exponent

/-!
# Two-sided bounds for the image probability

With `h = a + b + c` and `K = 2a + b`, the probability that a pairing maps a `K`-set onto a given `K`-set meeting
it in `2a` points is `cntN h a b / (2h)!`. Stirling's bounds express it through `ell`, and its product with
`C(2h, K)` is at least a constant times `√((b+1)/(K+1))`, because `J ≥ 0`.
-/

noncomputable section

open Real

open scoped Nat

namespace CriticalMixing.HCLower

lemma cntN_mul (a b c : ℕ) :
    cntN (a + b + c) a b * (a ! * c !) = (a + b + c)! * 2 ^ b * (2 * a)! * b ! * (2 * c)! := by
  have h1 : a + b + c - a = b + c := by omega
  have h2 : a + b + c - a - b = c := by omega
  have e1 := choose_fac a (b + c)
  have e2 := choose_fac b c
  rw [← add_assoc] at e1
  unfold cntN
  rw [h2, h1]
  calc (a + b + c).choose a * ((b + c).choose b * 2 ^ b) * ((2 * a)! * b ! * (b ! * (2 * c)!)) *
        (a ! * c !)
      = ((a + b + c).choose a * a ! * ((b + c).choose b * b ! * c !)) * 2 ^ b * (2 * a)! * b ! *
          (2 * c)! := by ring
    _ = _ := by rw [e2, e1]

/-- Stirling's main term. -/
def stir (n : ℝ) : ℝ := √(n + 1) * exp (ell n - n)

lemma stir_pos {n : ℝ} (hn : 0 ≤ n) : 0 < stir n := by unfold stir; positivity

lemma fac_lo (n : ℕ) : stir n ≤ (n ! : ℝ) := factorial_lower n

lemma fac_hi (n : ℕ) : (n ! : ℝ) ≤ 3 * stir n := factorial_upper n

lemma ell_two {x : ℝ} (hx : 0 ≤ x) : ell (2 * x) = 2 * ell x + 2 * x * log 2 := by
  rw [ell_mul two_pos hx]; unfold ell; ring

/-- The exponent of the image probability. -/
def EN (a b c : ℝ) : ℝ :=
  (ell (2 * a) + 2 * ell b + ell (2 * c) - ell (2 * (a + b + c))) / 2

lemma two_pow_eq (b : ℕ) : (2 : ℝ) ^ b = exp (b * log 2) := by
  rw [← log_pow, exp_log (by positivity)]

/-- The exponential parts of the five factorials combine to `EN`. -/
lemma stir_combine {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    stir (a + b + c) * exp (b * log 2) * stir (2 * a) * stir b * stir (2 * c) =
      (√(a + b + c + 1) * √(2 * a + 1) * √(b + 1) * √(2 * c + 1) /
        (√(a + 1) * √(c + 1) * √(2 * (a + b + c) + 1))) * exp (EN a b c) *
        (stir a * stir c * stir (2 * (a + b + c))) := by
  have e : exp (ell (a + b + c) - (a + b + c)) * exp (b * log 2) * exp (ell (2 * a) - 2 * a) *
      exp (ell b - b) * exp (ell (2 * c) - 2 * c)
      = exp (EN a b c) * (exp (ell a - a) * exp (ell c - c) *
          exp (ell (2 * (a + b + c)) - 2 * (a + b + c))) := by
    simp only [← exp_add]
    congr 1
    unfold EN
    have h1 := ell_two ha
    have h2 := ell_two hc
    have h3 := ell_two (x := a + b + c) (by positivity)
    rw [h1, h2, h3]; ring
  have s1 : √(a + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have s2 : √(c + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have s3 : √(2 * (a + b + c) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold stir
  calc _ = (√(a + b + c + 1) * √(2 * a + 1) * √(b + 1) * √(2 * c + 1)) *
        (exp (ell (a + b + c) - (a + b + c)) * exp (b * log 2) * exp (ell (2 * a) - 2 * a) *
          exp (ell b - b) * exp (ell (2 * c) - 2 * c)) := by ring
    _ = _ := by rw [e]; field_simp

/-- **Upper bound for the image probability.** -/
theorem cnt_upper (a b c : ℕ) :
    (cntN (a + b + c) a b : ℝ) ≤
      162 * √((b : ℝ) + 1) * exp (EN a b c) * ((2 * (a + b + c))! : ℝ) := by
  have key : (cntN (a + b + c) a b : ℝ) * ((a ! : ℝ) * c !)
      = ((a + b + c)! : ℝ) * 2 ^ b * ((2 * a)! : ℝ) * b ! * ((2 * c)! : ℝ) := by
    exact_mod_cast cntN_mul a b c
  have u1 := fac_hi (a + b + c)
  have u2 := fac_hi (2 * a)
  have u3 := fac_hi b
  have u4 := fac_hi (2 * c)
  have l1 := fac_lo a
  have l2 := fac_lo c
  have l3 := fac_lo (2 * (a + b + c))
  push_cast at u1 u2 u4 l3
  have pa := stir_pos (Nat.cast_nonneg (α := ℝ) a)
  have pb := stir_pos (Nat.cast_nonneg (α := ℝ) b)
  have pc := stir_pos (Nat.cast_nonneg (α := ℝ) c)
  have ph := stir_pos (n := (a : ℝ) + b + c) (by positivity)
  have p2a := stir_pos (n := 2 * (a : ℝ)) (by positivity)
  have p2c := stir_pos (n := 2 * (c : ℝ)) (by positivity)
  have p2h := stir_pos (n := 2 * ((a : ℝ) + b + c)) (by positivity)
  have hN : (0 : ℝ) ≤ (cntN (a + b + c) a b : ℝ) := Nat.cast_nonneg _
  have comb := stir_combine (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)
    (Nat.cast_nonneg (α := ℝ) c)
  have hR : √((a : ℝ) + b + c + 1) * √(2 * (a : ℝ) + 1) * √((b : ℝ) + 1) * √(2 * (c : ℝ) + 1) /
        (√((a : ℝ) + 1) * √((c : ℝ) + 1) * √(2 * ((a : ℝ) + b + c) + 1)) ≤ 2 * √((b : ℝ) + 1) := by
    have q1 : √((a : ℝ) + b + c + 1) ≤ √(2 * ((a : ℝ) + b + c) + 1) := by
      apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ (a : ℝ) + b + c := by positivity
      linarith
    have q2 : √(2 * (a : ℝ) + 1) ≤ √2 * √((a : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt; linarith
    have q3 : √(2 * (c : ℝ) + 1) ≤ √2 * √((c : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt; linarith
    have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    calc √((a : ℝ) + b + c + 1) * √(2 * (a : ℝ) + 1) * √((b : ℝ) + 1) * √(2 * (c : ℝ) + 1)
        ≤ √(2 * ((a : ℝ) + b + c) + 1) * (√2 * √((a : ℝ) + 1)) * √((b : ℝ) + 1) *
            (√2 * √((c : ℝ) + 1)) := by gcongr
      _ = (√2 * √2) * √((b : ℝ) + 1) *
            (√((a : ℝ) + 1) * √((c : ℝ) + 1) * √(2 * ((a : ℝ) + b + c) + 1)) := by ring
      _ = _ := by rw [hs]
  have h1 : (cntN (a + b + c) a b : ℝ) * (stir a * stir c) ≤
      81 * (stir ((a : ℝ) + b + c) * exp (b * log 2) * stir (2 * a) * stir b * stir (2 * c)) := by
    calc (cntN (a + b + c) a b : ℝ) * (stir a * stir c)
        ≤ (cntN (a + b + c) a b : ℝ) * ((a ! : ℝ) * c !) := by gcongr
      _ = ((a + b + c)! : ℝ) * 2 ^ b * ((2 * a)! : ℝ) * b ! * ((2 * c)! : ℝ) := key
      _ ≤ (3 * stir ((a : ℝ) + b + c)) * exp (b * log 2) * (3 * stir (2 * a)) * (3 * stir b) *
            (3 * stir (2 * c)) := by rw [two_pow_eq]; gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (mul_pos pa pc)
  rw [comb] at h1
  calc (cntN (a + b + c) a b : ℝ) * (stir a * stir c) ≤ _ := h1
    _ ≤ 81 * ((2 * √((b : ℝ) + 1)) * exp (EN a b c) *
          (stir a * stir c * ((2 * (a + b + c))! : ℝ))) := by gcongr
    _ = _ := by ring

/-- `EN` and the exponent of the binomial coefficient add up to `J / 2`. -/
lemma EN_add {a b c : ℝ} :
    EN a b c + (ell (2 * (a + b + c)) - ell (2 * a + b) - ell (2 * c + b))
      = J (2 * (a + b + c)) (2 * a + b) (2 * a) / 2 := by
  unfold EN J
  have e1 : 2 * (a + b + c) - (2 * a + b) = 2 * c + b := by ring
  have e2 : 2 * a + b - 2 * a = b := by ring
  have e3 : 2 * (a + b + c) - 2 * (2 * a + b) + 2 * a = 2 * c := by ring
  rw [e1, e2, e3]; ring

/-- **Lower bound for the image probability** relative to a uniform `K`-set. -/
theorem cnt_lower (a b c : ℕ) (hK : 0 < 2 * a + b) (hK' : 0 < 2 * c + b) :
    √(((b : ℝ) + 1) / (2 * a + b + 1)) * ((2 * (a + b + c))! : ℝ) / 162 ≤
      (cntN (a + b + c) a b : ℝ) * ((2 * (a + b + c)).choose (2 * a + b) : ℝ) := by
  have key : (cntN (a + b + c) a b : ℝ) * ((a ! : ℝ) * c !)
      = ((a + b + c)! : ℝ) * 2 ^ b * ((2 * a)! : ℝ) * b ! * ((2 * c)! : ℝ) := by
    exact_mod_cast cntN_mul a b c
  have hch : ((2 * (a + b + c)).choose (2 * a + b) : ℝ) * (((2 * a + b)! : ℝ) * ((2 * c + b)! : ℝ))
      = ((2 * (a + b + c))! : ℝ) := by
    have := choose_fac (2 * a + b) (2 * c + b)
    rw [show 2 * a + b + (2 * c + b) = 2 * (a + b + c) by ring] at this
    rw [← mul_assoc]; exact_mod_cast this
  have l1 := fac_lo (a + b + c)
  have l2 := fac_lo (2 * a)
  have l3 := fac_lo b
  have l4 := fac_lo (2 * c)
  have u1 := fac_hi a
  have u2 := fac_hi c
  have u3 := fac_hi (2 * a + b)
  have u4 := fac_hi (2 * c + b)
  push_cast at l1 l2 l4 u3 u4
  have pa := stir_pos (Nat.cast_nonneg (α := ℝ) a)
  have pb := stir_pos (Nat.cast_nonneg (α := ℝ) b)
  have pc := stir_pos (Nat.cast_nonneg (α := ℝ) c)
  have ph := stir_pos (n := (a : ℝ) + b + c) (by positivity)
  have p2a := stir_pos (n := 2 * (a : ℝ)) (by positivity)
  have p2c := stir_pos (n := 2 * (c : ℝ)) (by positivity)
  have p2h := stir_pos (n := 2 * ((a : ℝ) + b + c)) (by positivity)
  have pK := stir_pos (n := 2 * (a : ℝ) + b) (by positivity)
  have pK' := stir_pos (n := 2 * (c : ℝ) + b) (by positivity)
  have comb := stir_combine (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)
    (Nat.cast_nonneg (α := ℝ) c)
  have hKr : (0 : ℝ) < 2 * (a : ℝ) + b := by exact_mod_cast hK
  have hKr' : (0 : ℝ) < 2 * (c : ℝ) + b := by exact_mod_cast hK'
  -- the square roots
  set R := √((a : ℝ) + b + c + 1) * √(2 * (a : ℝ) + 1) * √((b : ℝ) + 1) * √(2 * (c : ℝ) + 1) /
        (√((a : ℝ) + 1) * √((c : ℝ) + 1) * √(2 * ((a : ℝ) + b + c) + 1)) with hRdef
  have hR : √(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 * (√(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1))
      ≤ R * √(2 * ((a : ℝ) + b + c) + 1) := by
    have e1 : R * √(2 * ((a : ℝ) + b + c) + 1) = √((a : ℝ) + b + c + 1) * √((b : ℝ) + 1) *
        ((√(2 * (a : ℝ) + 1) / √((a : ℝ) + 1)) * (√(2 * (c : ℝ) + 1) / √((c : ℝ) + 1))) := by
      rw [hRdef]
      have s1 : √((a : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have s2 : √((c : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have s3 : √(2 * ((a : ℝ) + b + c) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    have q1 : 1 ≤ √(2 * (a : ℝ) + 1) / √((a : ℝ) + 1) := by
      rw [one_le_div (by positivity)]; apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have q2 : 1 ≤ √(2 * (c : ℝ) + 1) / √((c : ℝ) + 1) := by
      rw [one_le_div (by positivity)]; apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      linarith
    have q3 : √(2 * (c : ℝ) + b + 1) ≤ 2 * √((a : ℝ) + b + c + 1) := by
      have : √(4 * ((a : ℝ) + b + c + 1)) = 2 * √((a : ℝ) + b + c + 1) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]; apply Real.sqrt_le_sqrt
      have h1 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      linarith
    have e2 : √(((b : ℝ) + 1) / (2 * a + b + 1)) * √(2 * (a : ℝ) + b + 1) = √((b : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have hq : 1 ≤ (√(2 * (a : ℝ) + 1) / √((a : ℝ) + 1)) * (√(2 * (c : ℝ) + 1) / √((c : ℝ) + 1)) :=
      one_le_mul_of_one_le_of_one_le q1 q2
    rw [e1]
    calc √(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 * (√(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1))
        = (√(((b : ℝ) + 1) / (2 * a + b + 1)) * √(2 * (a : ℝ) + b + 1)) / 2 *
            √(2 * (c : ℝ) + b + 1) := by ring
      _ = √((b : ℝ) + 1) / 2 * √(2 * (c : ℝ) + b + 1) := by rw [e2]
      _ ≤ √((b : ℝ) + 1) / 2 * (2 * √((a : ℝ) + b + c + 1)) := by gcongr
      _ = √((a : ℝ) + b + c + 1) * √((b : ℝ) + 1) * 1 := by ring
      _ ≤ _ := by gcongr
  -- the exponentials
  have hJ : 0 ≤ J (2 * ((a : ℝ) + b + c)) (2 * a + b) (2 * a) := by
    refine J_nonneg hKr (by linarith) (by positivity) ?_ ?_
    · have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    · have h3 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      linarith
  have hexp : stir (2 * (a : ℝ) + b) * stir (2 * (c : ℝ) + b)
      ≤ √(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1) *
        (exp (EN a b c) * exp (ell (2 * ((a : ℝ) + b + c)) - 2 * ((a : ℝ) + b + c))) := by
    unfold stir
    have e3 : exp (ell (2 * (a : ℝ) + b) - (2 * a + b)) * exp (ell (2 * (c : ℝ) + b) - (2 * c + b))
        ≤ exp (EN a b c) * exp (ell (2 * ((a : ℝ) + b + c)) - 2 * ((a : ℝ) + b + c)) := by
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      have := EN_add (a := (a : ℝ)) (b := b) (c := c)
      linarith
    calc _ = √(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1) *
          (exp (ell (2 * (a : ℝ) + b) - (2 * a + b)) * exp (ell (2 * (c : ℝ) + b) - (2 * c + b))) := by
            ring
      _ ≤ _ := by gcongr
  -- assemble
  have hN : (0 : ℝ) ≤ (cntN (a + b + c) a b : ℝ) := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ ((2 * (a + b + c)).choose (2 * a + b) : ℝ) := Nat.cast_nonneg _
  have step1 : stir ((a : ℝ) + b + c) * exp (b * log 2) * stir (2 * a) * stir b * stir (2 * c)
      ≤ 9 * ((cntN (a + b + c) a b : ℝ) * (stir a * stir c)) := by
    calc _ ≤ ((a + b + c)! : ℝ) * 2 ^ b * ((2 * a)! : ℝ) * b ! * ((2 * c)! : ℝ) := by
          rw [two_pow_eq]; gcongr
      _ = (cntN (a + b + c) a b : ℝ) * ((a ! : ℝ) * c !) := key.symm
      _ ≤ (cntN (a + b + c) a b : ℝ) * ((3 * stir a) * (3 * stir c)) := by gcongr
      _ = _ := by ring
  have step2 : R * exp (EN a b c) * stir (2 * ((a : ℝ) + b + c)) ≤ 9 * (cntN (a + b + c) a b : ℝ) := by
    rw [comb] at step1
    refine le_of_mul_le_mul_right ?_ (mul_pos pa pc)
    calc _ = R * exp (EN a b c) * (stir a * stir c * stir (2 * ((a : ℝ) + b + c))) := by ring
      _ ≤ _ := step1
      _ = _ := by ring
  have step3 : ((2 * (a + b + c))! : ℝ) ≤
      9 * (((2 * (a + b + c)).choose (2 * a + b) : ℝ) * (stir (2 * (a : ℝ) + b) * stir (2 * (c : ℝ) + b))) := by
    rw [← hch]
    calc _ ≤ ((2 * (a + b + c)).choose (2 * a + b) : ℝ) *
          ((3 * stir (2 * (a : ℝ) + b)) * (3 * stir (2 * (c : ℝ) + b))) := by gcongr
      _ = _ := by ring
  have step4 : √(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 *
      (stir (2 * (a : ℝ) + b) * stir (2 * (c : ℝ) + b)) ≤ 9 * (cntN (a + b + c) a b : ℝ) := by
    refine le_trans ?_ step2
    calc _ ≤ √(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 *
          (√(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1) *
            (exp (EN a b c) * exp (ell (2 * ((a : ℝ) + b + c)) - 2 * ((a : ℝ) + b + c)))) := by gcongr
      _ = (√(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 *
          (√(2 * (a : ℝ) + b + 1) * √(2 * (c : ℝ) + b + 1))) *
            (exp (EN a b c) * exp (ell (2 * ((a : ℝ) + b + c)) - 2 * ((a : ℝ) + b + c))) := by ring
      _ ≤ (R * √(2 * ((a : ℝ) + b + c) + 1)) *
            (exp (EN a b c) * exp (ell (2 * ((a : ℝ) + b + c)) - 2 * ((a : ℝ) + b + c))) := by gcongr
      _ = _ := by unfold stir; ring
  have hs0 : 0 ≤ √(((b : ℝ) + 1) / (2 * a + b + 1)) := Real.sqrt_nonneg _
  calc √(((b : ℝ) + 1) / (2 * a + b + 1)) * ((2 * (a + b + c))! : ℝ) / 162
      ≤ √(((b : ℝ) + 1) / (2 * a + b + 1)) *
          (9 * (((2 * (a + b + c)).choose (2 * a + b) : ℝ) *
            (stir (2 * (a : ℝ) + b) * stir (2 * (c : ℝ) + b)))) / 162 := by gcongr
    _ = ((2 * (a + b + c)).choose (2 * a + b) : ℝ) / 9 *
          (√(((b : ℝ) + 1) / (2 * a + b + 1)) / 2 *
            (stir (2 * (a : ℝ) + b) * stir (2 * (c : ℝ) + b))) := by ring
    _ ≤ ((2 * (a + b + c)).choose (2 * a + b) : ℝ) / 9 * (9 * (cntN (a + b + c) a b : ℝ)) := by gcongr
    _ = _ := by ring

end CriticalMixing.HCLower
