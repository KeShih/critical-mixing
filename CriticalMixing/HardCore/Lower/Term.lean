import CriticalMixing.HardCore.Lower.CntBound
import CriticalMixing.HardCore.Lower.CoefUpper

/-!
# The bound on one term of the average partition function

For `|S| = k` and `2j` half-edges of `S` paired inside `S`, the exponents combine to
`-(1/2 - 1/Δ) J`, which is nonpositive for every `Δ ≥ 3`.
-/

noncomputable section

open Real

open scoped Nat

namespace CriticalMixing.HCLower

/-- One term of the average partition function. -/
def term (d m h k j : ℕ) : ℝ :=
  (m.choose k : ℝ) * lam d ^ k * ((cntN h j (k * (d + 1) - 2 * j) : ℝ) / ((2 * h)! : ℝ)) *
    (coef d k (2 * j) * coef d (m - k) (k * (d + 1) - 2 * j))

lemma ent_scale {D a b : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ent (D * a) (D * b) = D * ent a b := by
  unfold ent
  rw [← mul_add, ell_mul hD (by linarith), ell_mul hD ha, ell_mul hD hb]; ring

/-- **The exponents combine to `J`.** Here `K = 2a + b` and `L = 2(a+b+c)`. -/
lemma exponent_combine {D x y a b c la : ℝ} (hD : 0 < D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hK : D * x = 2 * a + b) (hL : D * y = 2 * c + b) :
    ent x y + x * la + EN a b c
      + (-(2 * a / D) * la + (D - 1) / D * ent (2 * a) b)
      + (-(b / D) * la + (D - 1) / D * ent b (2 * c))
      = -((D - 2) / (2 * D)) * J (2 * (a + b + c)) (2 * a + b) (2 * a) := by
  have h1 := ent_scale hD hx hy
  rw [hK, hL] at h1
  have h2 : ent x y = ent (2 * a + b) (2 * c + b) / D := by rw [h1]; field_simp
  have h3 : x = (2 * a + b) / D := by rw [← hK]; field_simp
  rw [h2]
  unfold ent EN J
  have e1 : 2 * a + b + (2 * c + b) = 2 * (a + b + c) := by ring
  have e2 : 2 * (a + b + c) - (2 * a + b) = 2 * c + b := by ring
  have e3 : 2 * a + b - 2 * a = b := by ring
  have e4 : 2 * (a + b + c) - 2 * (2 * a + b) + 2 * a = 2 * c := by ring
  have e5 : b + 2 * c = 2 * c + b := by ring
  rw [e1, e2, e3, e4, e5]
  nth_rewrite 1 [h3]
  field_simp
  ring

variable {d : ℕ}

lemma coef_mainT_nonneg {q r : ℕ} (hd : 2 ≤ d) : 0 ≤ Lam d ^ q * exp (mainT d q r) := by
  have := Lam_pos hd
  positivity

/-- **The term bound.** -/
theorem term_bound (hd : 2 ≤ d) {m h k j : ℕ} (hm : m * (d + 1) = 2 * h) (hk : 2 * k ≤ m)
    (hj : 2 * j ≤ k * (d + 1)) {A1 A0 X : ℝ} (hA1 : 0 ≤ A1) (_hA0 : 0 ≤ A0)
    (h1 : coef d k (2 * j) ≤ A1 * (Lam d ^ k * exp (mainT d k (2 * j))))
    (h0 : coef d (m - k) (k * (d + 1) - 2 * j) ≤
      A0 * (Lam d ^ (m - k) * exp (-X) * exp (mainT d (m - k) (k * (d + 1) - 2 * j)))) :
    term d m h k j ≤ 972 * A1 * (A0 * √(((k * (d + 1) - 2 * j : ℕ) : ℝ) + 1)) / √((k : ℝ) + 1) *
      (Lam d ^ m * exp (-(((d : ℝ) - 1) / (2 * (d + 1))) *
        J ((2 * h : ℕ) : ℝ) ((k * (d + 1) : ℕ) : ℝ) ((2 * j : ℕ) : ℝ) - X)) := by
  have hd2 := two_le_cast hd
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  obtain ⟨b, hb⟩ : ∃ b, k * (d + 1) = 2 * j + b := ⟨k * (d + 1) - 2 * j, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, m = k + y := ⟨m - k, by omega⟩
  have hKh : k * (d + 1) ≤ h := by
    have : 2 * (k * (d + 1)) ≤ 2 * h := by
      rw [← hm]
      calc 2 * (k * (d + 1)) = (2 * k) * (d + 1) := by ring
        _ ≤ m * (d + 1) := Nat.mul_le_mul_right _ hk
    omega
  obtain ⟨c, hc⟩ : ∃ c, h = j + b + c := ⟨h - j - b, by omega⟩
  have hb' : k * (d + 1) - 2 * j = b := by omega
  have hy' : m - k = y := by omega
  have hyD : y * (d + 1) = 2 * c + b := by
    have : (k + y) * (d + 1) = 2 * (j + b + c) := by rw [← hy, ← hc]; exact hm
    rw [add_mul] at this; omega
  rw [hb', hy'] at h0
  rw [hb']
  -- the three prefactors
  have u1 := choose_upper k y
  rw [← hy] at u1
  have hky : (k : ℝ) ≤ y := by exact_mod_cast (by omega : k ≤ y)
  have s1 : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have s2 : 0 < √((y : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have u1' : (m.choose k : ℝ) ≤ 6 / √((k : ℝ) + 1) * exp (ent k y) := by
    refine u1.trans ?_
    gcongr
    have h3 : √((k : ℝ) + y + 1) ≤ 2 * √((y : ℝ) + 1) := by
      have e : 2 * √((y : ℝ) + 1) = √(4 * ((y : ℝ) + 1)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [e]; apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) s1]
    calc 3 * √((k : ℝ) + y + 1) * √((k : ℝ) + 1) ≤ 3 * (2 * √((y : ℝ) + 1)) * √((k : ℝ) + 1) := by
          gcongr
      _ = _ := by ring
  have u2 := cnt_upper j b c
  rw [← hc] at u2
  have hF : (0 : ℝ) < ((2 * h)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have u2' : (cntN h j b : ℝ) / ((2 * h)! : ℝ) ≤ 162 * √((b : ℝ) + 1) * exp (EN j b c) := by
    rw [div_le_iff₀ hF]; exact u2
  -- the exponent
  have rD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hexp := exponent_combine (la := log (lam d)) rD (Nat.cast_nonneg (α := ℝ) k)
    (Nat.cast_nonneg (α := ℝ) y) (a := j) (b := b) (c := c)
    (by have : (k : ℝ) * (d + 1) = 2 * j + b := by exact_mod_cast hb
        linarith)
    (by have : (y : ℝ) * (d + 1) = 2 * c + b := by exact_mod_cast hyD
        linarith)
  have m1 : mainT d k (2 * j) = -(2 * (j : ℝ) / (d + 1)) * log (lam d)
      + ((d : ℝ) + 1 - 1) / (d + 1) * ent (2 * (j : ℝ)) b := by
    unfold mainT
    have e : (((d + 1) * k : ℕ) : ℝ) - ((2 * j : ℕ) : ℝ) = b := by
      have : (((d + 1) * k : ℕ) : ℝ) = ((2 * j + b : ℕ) : ℝ) := by rw [mul_comm, hb]
      rw [this]; push_cast; ring
    rw [e]; push_cast; ring
  have m0 : mainT d y b = -((b : ℝ) / (d + 1)) * log (lam d)
      + ((d : ℝ) + 1 - 1) / (d + 1) * ent (b : ℝ) (2 * c) := by
    unfold mainT
    have e : (((d + 1) * y : ℕ) : ℝ) - (b : ℝ) = 2 * c := by
      have : (((d + 1) * y : ℕ) : ℝ) = ((2 * c + b : ℕ) : ℝ) := by rw [mul_comm, hyD]
      rw [this]; push_cast; ring
    rw [e]; ring
  have hJ : J ((2 * h : ℕ) : ℝ) ((k * (d + 1) : ℕ) : ℝ) ((2 * j : ℕ) : ℝ)
      = J (2 * ((j : ℝ) + b + c)) (2 * j + b) (2 * j) := by
    rw [hb, hc]; push_cast; rfl
  have hE : ent (k : ℝ) y + k * log (lam d) + EN j b c + mainT d k (2 * j) + mainT d y b
      = -(((d : ℝ) - 1) / (2 * (d + 1))) *
        J ((2 * h : ℕ) : ℝ) ((k * (d + 1) : ℕ) : ℝ) ((2 * j : ℕ) : ℝ) := by
    rw [hJ, m1, m0, hexp]; ring
  have hlk : lam d ^ k = exp (k * log (lam d)) := by rw [← log_pow, exp_log (by positivity)]
  have c1 := coef_nonneg hd k (2 * j)
  have c0 := coef_nonneg hd y b
  have hLm : Lam d ^ m = Lam d ^ k * Lam d ^ y := by rw [hy, pow_add]
  unfold term
  rw [hb', hy']
  calc (m.choose k : ℝ) * lam d ^ k * ((cntN h j b : ℝ) / ((2 * h)! : ℝ)) *
        (coef d k (2 * j) * coef d y b)
      ≤ (6 / √((k : ℝ) + 1) * exp (ent k y)) * lam d ^ k *
          (162 * √((b : ℝ) + 1) * exp (EN j b c)) *
          ((A1 * (Lam d ^ k * exp (mainT d k (2 * j)))) *
            (A0 * (Lam d ^ y * exp (-X) * exp (mainT d y b)))) := by gcongr
    _ = 972 * A1 * (A0 * √((b : ℝ) + 1)) / √((k : ℝ) + 1) * (Lam d ^ m *
          (exp (ent k y) * exp (k * log (lam d)) * exp (EN j b c) * exp (mainT d k (2 * j)) *
            exp (mainT d y b) * exp (-X))) := by rw [hlk, hLm]; ring
    _ = _ := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, hE, ← exp_add]; ring_nf

end CriticalMixing.HCLower
