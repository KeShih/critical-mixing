import CriticalMixing.HardCore.Lower.Binom
import CriticalMixing.HardCore.Lower.WExp

/-!
# Lower bound for the first moment of a uniform bijection in the window
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

variable {d : ℕ}

/-- The five entropy terms add up to `m φ(x, y)`. -/
lemma exponent_eq {m x y : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ent (m * x) (m * (1 - x)) + ent (m * y) (m * (1 - y)) + (m * x + m * y) * log (lam d)
      + ent ((d + 1) * m * x) ((d + 1) * m * (1 - x - y))
      - ent ((d + 1) * m * x) ((d + 1) * m * (1 - x)) = m * phi d x y := by
  have hD : (0 : ℝ) < (d + 1) * m := by positivity
  unfold ent phi
  have e1 : m * x + m * (1 - x) = m := by ring
  have e2 : m * y + m * (1 - y) = m := by ring
  have e3 : (d + 1) * m * x + (d + 1) * m * (1 - x - y) = (d + 1) * m * (1 - y) := by ring
  have e4 : (d + 1) * m * x + (d + 1) * m * (1 - x) = (d + 1) * m := by ring
  rw [e1, e2, e3, e4, ell_mul hm hx, ell_mul hm (by linarith : 0 ≤ 1 - x), ell_mul hm hy,
    ell_mul hm (by linarith : 0 ≤ 1 - y), ell_mul hD hx, ell_mul hD (by linarith : 0 ≤ 1 - y),
    ell_mul hD (by linarith : 0 ≤ 1 - x), ell_mul hD (by linarith : 0 ≤ 1 - x - y)]
  ring

/-- One binomial coefficient from below, with only the small index in the prefactor. -/
lemma choose_lower' (a b : ℕ) : exp (ent a b) ≤ 9 * √((a : ℝ) + 1) * ((a + b).choose a : ℝ) := by
  have h := choose_lower a b
  have s1 : 0 < √((a : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have s2 : 0 < √((b : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 1 / √((a : ℝ) + 1) ≤ √((a : ℝ) + b + 1) / (√((a : ℝ) + 1) * √((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ s1 (by positivity)]
    have : √((b : ℝ) + 1) ≤ √((a : ℝ) + b + 1) := by
      apply Real.sqrt_le_sqrt; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith
    nlinarith
  have h2 : 1 / √((a : ℝ) + 1) * exp (ent a b) / 9 ≤ ((a + b).choose a : ℝ) := by
    refine le_trans ?_ h; gcongr
  calc exp (ent a b) = 9 * √((a : ℝ) + 1) * (1 / √((a : ℝ) + 1) * exp (ent a b) / 9) := by
        field_simp
    _ ≤ _ := by gcongr

/-- The ratio of two binomial coefficients with the same lower index. -/
lemma choose_ratio (K X Y : ℕ) (h : X ≤ Y) :
    ((K + Y).choose K : ℝ) * exp (ent K X - ent K Y) ≤ 27 * ((K + X).choose K : ℝ) := by
  have h1 := choose_upper K Y
  have h2 := choose_lower K X
  have s0 : 0 < √((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have s1 : 0 < √((X : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have s2 : 0 < √((Y : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hXY : (X : ℝ) ≤ Y := by exact_mod_cast h
  have h3 : √((K : ℝ) + Y + 1) / (√((K : ℝ) + 1) * √((Y : ℝ) + 1)) ≤
      √((K : ℝ) + X + 1) / (√((K : ℝ) + 1) * √((X : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : √((K : ℝ) + Y + 1) * √((X : ℝ) + 1) ≤ √((K : ℝ) + X + 1) * √((Y : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    calc √((K : ℝ) + Y + 1) * (√((K : ℝ) + 1) * √((X : ℝ) + 1))
        = √((K : ℝ) + 1) * (√((K : ℝ) + Y + 1) * √((X : ℝ) + 1)) := by ring
      _ ≤ √((K : ℝ) + 1) * (√((K : ℝ) + X + 1) * √((Y : ℝ) + 1)) := by gcongr
      _ = _ := by ring
  calc ((K + Y).choose K : ℝ) * exp (ent K X - ent K Y)
      ≤ 3 * (√((K : ℝ) + Y + 1) / (√((K : ℝ) + 1) * √((Y : ℝ) + 1))) * exp (ent K Y) *
          exp (ent K X - ent K Y) := by gcongr
    _ = 3 * (√((K : ℝ) + Y + 1) / (√((K : ℝ) + 1) * √((Y : ℝ) + 1))) *
          (exp (ent K Y) * exp (ent K X - ent K Y)) := by ring
    _ = 3 * (√((K : ℝ) + Y + 1) / (√((K : ℝ) + 1) * √((Y : ℝ) + 1))) * exp (ent K X) := by
        rw [← exp_add]; congr 2; ring
    _ ≤ 3 * (√((K : ℝ) + X + 1) / (√((K : ℝ) + 1) * √((X : ℝ) + 1))) * exp (ent K X) := by gcongr
    _ = 27 * (√((K : ℝ) + X + 1) / (√((K : ℝ) + 1) * √((X : ℝ) + 1)) * exp (ent K X) / 9) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
/-- **The first moment in the window.** -/
theorem w_lower (hd : 2 ≤ d) {M k l : ℕ} (hM : 8 ≤ M) (hk : M ≤ k) (hk' : 4 * k ≤ 5 * M)
    (hl : l ≤ M) (hkl : 2 * M ≤ k + l)
    (hp : (M : ℝ) * (((k : ℝ) - M) / M) ^ 4 ≤ 16)
    (hq : (M : ℝ) * (((k : ℝ) + l - 2 * M) / M) ^ 2 ≤ 1) :
    Lam d ^ ((d + 1) * M) * exp (-38) * ((((d + 1) * M * (d + 1)).choose (k * (d + 1)) : ℕ) : ℝ) ≤
      4374 * M * (((((d + 1) * M).choose k : ℕ) : ℝ) * ((((d + 1) * M).choose l : ℕ) : ℝ) *
        lam d ^ (k + l) * (((((d + 1) * M - l) * (d + 1)).choose (k * (d + 1)) : ℕ) : ℝ)) := by
  set D := d + 1 with hD
  set m := D * M with hm
  have rd := two_le_cast hd
  have rM : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have rDd : (D : ℝ) = d + 1 := by rw [hD]; push_cast; ring
  have hD0 : (0 : ℝ) < D := by rw [rDd]; linarith
  have rm : (m : ℝ) = D * M := by rw [hm]; push_cast; ring
  have hm0 : (0 : ℝ) < m := by rw [rm]; positivity
  have h3M : 3 * M ≤ m := Nat.mul_le_mul_right M (by omega)
  have rk : (M : ℝ) ≤ k := by exact_mod_cast hk
  have rk' : 4 * (k : ℝ) ≤ 5 * M := by exact_mod_cast hk'
  have rl : (l : ℝ) ≤ M := by exact_mod_cast hl
  have rkl : 2 * (M : ℝ) ≤ k + l := by exact_mod_cast hkl
  -- complements
  obtain ⟨kc, hkc⟩ : ∃ kc, m = k + kc := ⟨m - k, by omega⟩
  obtain ⟨lc, hlc⟩ : ∃ lc, m = l + lc := ⟨m - l, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, m - l = k + u := ⟨m - l - k, by omega⟩
  have e1 : (m - l) * D = k * D + u * D := by rw [hu, add_mul]
  have e2 : m * D = k * D + kc * D := by rw [← add_mul, ← hkc]
  have huk : u * D ≤ kc * D := Nat.mul_le_mul_right D (by omega)
  have b1 := choose_lower' k kc
  have b2 := choose_lower' l lc
  have b3 := choose_ratio (k * D) (u * D) (kc * D) huk
  rw [← hkc] at b1
  rw [← hlc] at b2
  rw [← e1, ← e2] at b3
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  -- the exponent
  set x := (k : ℝ) / m with hx
  set y := (l : ℝ) / m with hy
  have hxm : m * x = k := by rw [hx]; field_simp
  have hym : m * y = l := by rw [hy]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have rkc : (kc : ℝ) = m * (1 - x) := by
    have : (m : ℝ) = k + kc := by exact_mod_cast hkc
    linear_combination -this + hxm
  have rlc : (lc : ℝ) = m * (1 - y) := by
    have : (m : ℝ) = l + lc := by exact_mod_cast hlc
    linear_combination -this + hym
  have ru : (u : ℝ) = m * (1 - x - y) := by
    have h1 : m = l + (k + u) := by omega
    have : (m : ℝ) = l + (k + u) := by exact_mod_cast h1
    linear_combination -this + hym + hxm
  have hxy : x + y ≤ 1 := by
    have h1 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    rw [ru] at h1
    have := nonneg_of_mul_nonneg_right h1 hm0
    linarith
  have hexp := exponent_eq (d := d) hm0 hx0 hy0 hxy
  rw [hxm, hym, ← rkc, ← rlc] at hexp
  have t1 : ((d : ℝ) + 1) * m * x = ((k * D : ℕ) : ℝ) := by
    push_cast; rw [← rDd]; linear_combination (D : ℝ) * hxm
  have t2 : ((d : ℝ) + 1) * m * (1 - x - y) = ((u * D : ℕ) : ℝ) := by
    push_cast; rw [← rDd, ru]; ring
  have t3 : ((d : ℝ) + 1) * m * (1 - x) = ((kc * D : ℕ) : ℝ) := by
    push_cast; rw [← rDd, rkc]; ring
  rw [t1, t2, t3] at hexp
  -- the window bound
  set p := ((k : ℝ) - M) / M with hpdef
  set q := ((k : ℝ) + l - 2 * M) / M with hqdef
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hM0.le
  have hp1 : p ≤ 1 / 4 := by rw [hpdef, div_le_iff₀ hM0]; linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hM0.le
  have hqp : q ≤ p := by
    rw [hpdef, hqdef]; exact div_le_div_of_nonneg_right (by linarith) hM0.le
  have hw := phi_window hd hp0 hp1 hq0 hqp
  have x1 : (1 + p) / ((d : ℝ) + 1) = x := by
    rw [hx, rm, ← rDd, hpdef]; field_simp; ring
  have y1 : (1 + (-p + q)) / ((d : ℝ) + 1) = y := by
    rw [hy, rm, ← rDd, hpdef, hqdef]; field_simp; ring
  rw [x1, y1] at hw
  have hE : m * log (Lam d) - 38 ≤ m * phi d x y := by
    have h1 := mul_le_mul_of_nonneg_left hw hM0.le
    have h2 : (m : ℝ) = (d + 1) * M := by rw [rm, rDd]
    rw [h2]; linarith
  rw [← hexp] at hE
  -- multiply the three bounds
  have hpow : Lam d ^ m = exp (m * log (Lam d)) := by rw [← log_pow, exp_log (by positivity)]
  have hlpow : lam d ^ (k + l) = exp (((k : ℝ) + l) * log (lam d)) := by
    have : ((k : ℝ) + l) * log (lam d) = ((k + l : ℕ) : ℝ) * log (lam d) := by push_cast; ring
    rw [this, ← log_pow, exp_log (by positivity)]
  have hsq : √((k : ℝ) + 1) * √((l : ℝ) + 1) ≤ 2 * M := by
    have h1 : √((k : ℝ) + 1) ≤ √(2 * M) := by apply Real.sqrt_le_sqrt; linarith
    have h2 : √((l : ℝ) + 1) ≤ √(2 * M) := by apply Real.sqrt_le_sqrt; linarith
    calc √((k : ℝ) + 1) * √((l : ℝ) + 1) ≤ √(2 * M) * √(2 * M) := by gcongr
      _ = 2 * M := Real.mul_self_sqrt (by positivity)
  set c1 := ((m.choose k : ℕ) : ℝ)
  set c2 := ((m.choose l : ℕ) : ℝ)
  set c3 := ((((m - l) * D).choose (k * D) : ℕ) : ℝ)
  set c4 := (((m * D).choose (k * D) : ℕ) : ℝ)
  have p1 : 0 ≤ c1 := Nat.cast_nonneg _
  have p2 : 0 ≤ c2 := Nat.cast_nonneg _
  have p3 : 0 ≤ c3 := Nat.cast_nonneg _
  have p4 : 0 ≤ c4 := Nat.cast_nonneg _
  calc Lam d ^ m * exp (-38) * c4 = exp (m * log (Lam d) - 38) * c4 := by
        rw [hpow, ← exp_add]; ring_nf
    _ ≤ exp (ent (k : ℝ) kc + ent (l : ℝ) lc + ((k : ℝ) + l) * log (lam d)
          + ent ((k * D : ℕ) : ℝ) ((u * D : ℕ) : ℝ) - ent ((k * D : ℕ) : ℝ) ((kc * D : ℕ) : ℝ)) * c4 := by
        gcongr
    _ = exp (ent (k : ℝ) kc) * exp (ent (l : ℝ) lc) * lam d ^ (k + l) *
          (c4 * exp (ent ((k * D : ℕ) : ℝ) ((u * D : ℕ) : ℝ)
            - ent ((k * D : ℕ) : ℝ) ((kc * D : ℕ) : ℝ))) := by
        rw [hlpow, add_sub_assoc, exp_add, exp_add, exp_add]; ring
    _ ≤ (9 * √((k : ℝ) + 1) * c1) * (9 * √((l : ℝ) + 1) * c2) * lam d ^ (k + l) * (27 * c3) := by
        gcongr
    _ = 2187 * (√((k : ℝ) + 1) * √((l : ℝ) + 1)) * (c1 * c2 * lam d ^ (k + l) * c3) := by ring
    _ ≤ 2187 * (2 * M) * (c1 * c2 * lam d ^ (k + l) * c3) := by gcongr
    _ = _ := by ring

end CriticalMixing.HCLower
