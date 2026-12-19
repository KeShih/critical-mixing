import CriticalMixing.HardCore.Lower.Term
import CriticalMixing.HardCore.Lower.Decay

/-!
# One term, with all deficits collected

For `1 ≤ k ≤ 100 M`, `2k ≤ m` the term is at most a constant times
`A e^{-J/24} · e^{-J/24} · (k+1)^{-1/2} · Λ^m · exp (-c M min(1, (k/M - 1)^4) / 10^7)`,
where `A` is the prefactor of the coefficient belonging to `S`.
-/

noncomputable section

open Real

open scoped Nat

namespace CriticalMixing.HCLower

/-- The exponent `J` of a term, as a function of natural numbers. -/
def Jn (d h k j : ℕ) : ℝ :=
  J ((2 * h : ℕ) : ℝ) ((k * (d + 1) : ℕ) : ℝ) ((2 * j : ℕ) : ℝ)

/-- Standing assumptions on the parameters. -/
structure Par (d M m h k j : ℕ) : Prop where
  hd : 2 ≤ d
  hM : 1 ≤ M
  hm : m = (d + 1) * M
  hh : m * (d + 1) = 2 * h
  hk : 1 ≤ k
  hk2 : 2 * k ≤ m
  hj : 2 * j ≤ k * (d + 1)

variable {d M m h k j : ℕ}

namespace Par

lemma rL (P : Par d M m h k j) : ((2 * h : ℕ) : ℝ) = ((d : ℝ) + 1) ^ 2 * M := by
  rw [← P.hh, P.hm]; push_cast; ring

lemma center (P : Par d M m h k j) :
    ((k * (d + 1) : ℕ) : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ) = (k : ℝ) ^ 2 / M := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast P.hM
  rw [P.rL]; push_cast; field_simp

lemma basic (P : Par d M m h k j) :
    (0 : ℝ) < ((k * (d + 1) : ℕ) : ℝ) ∧ 2 * ((k * (d + 1) : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) ∧
      ((2 * j : ℕ) : ℝ) ≤ ((k * (d + 1) : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have := P.hk
    exact_mod_cast (by positivity : 0 < k * (d + 1))
  · have : 2 * (k * (d + 1)) ≤ 2 * h := by
      rw [← P.hh]
      calc 2 * (k * (d + 1)) = (2 * k) * (d + 1) := by ring
        _ ≤ m * (d + 1) := Nat.mul_le_mul_right _ P.hk2
    exact_mod_cast this
  · exact_mod_cast P.hj

lemma J_quad (P : Par d M m h k j) : quad ((2 * j : ℕ) : ℝ) ((k : ℝ) ^ 2 / M) ≤ Jn d h k j := by
  obtain ⟨b1, b2, b3⟩ := P.basic
  have b0 : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
  have := J_lower (L := ((2 * h : ℕ) : ℝ)) b1 (by linarith) b0 b3 (by linarith)
  rw [P.center] at this
  exact this

lemma J_nonneg' (P : Par d M m h k j) : 0 ≤ Jn d h k j :=
  (quad_nonneg (Nat.cast_nonneg _)).trans P.J_quad

lemma r0_pos (P : Par d M m h k j) : (0 : ℝ) < (k : ℝ) ^ 2 / M := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast P.hM
  have h2 : (0 : ℝ) < k := by exact_mod_cast P.hk
  positivity

lemma r0_le (P : Par d M m h k j) (hk : k ≤ 100 * M) : (k : ℝ) ^ 2 / M ≤ 10000 * M := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast P.hM
  have h2 : (k : ℝ) ≤ 100 * M := by exact_mod_cast hk
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_iff₀ h1]; nlinarith

end Par

set_option maxHeartbeats 1600000 in
/-- **One term with all deficits.** -/
theorem term_final {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (H : OneVarAt c) (P : Par d M m h k j)
    (hk100 : k ≤ 100 * M) {A1 : ℝ} (hA1 : 0 ≤ A1)
    (h1 : coef d k (2 * j) ≤ A1 * (Lam d ^ k * exp (mainT d k (2 * j)))) :
    term d m h k j ≤ 1656288 * (A1 * exp (-(Jn d h k j / 24))) * exp (-(Jn d h k j / 24))
      / √((k : ℝ) + 1) * Lam d ^ m *
        exp (-(c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4)))) := by
  have hd := P.hd
  have hd2 := two_le_cast hd
  have hLam := Lam_pos hd
  have rM : (1 : ℝ) ≤ M := by exact_mod_cast P.hM
  have rM0 : (0 : ℝ) < M := by linarith
  have rk : (1 : ℝ) ≤ k := by exact_mod_cast P.hk
  have rk100 : (k : ℝ) ≤ 100 * M := by exact_mod_cast hk100
  obtain ⟨b1, b2, b3⟩ := P.basic
  have hJ0 := P.J_nonneg'
  set q := m - k with hq
  set b := k * (d + 1) - 2 * j with hb
  have hkm := P.hk2
  have hk1 := P.hk
  have hq0 : 0 < q := by omega
  have rq0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have rm : (m : ℝ) = (d + 1) * M := by rw [P.hm]; push_cast; ring
  have rq : (q : ℝ) = (d + 1) * M - k := by
    rw [hq, Nat.cast_sub (by omega), rm]
  have rkm : 2 * (k : ℝ) ≤ (d + 1) * M := by rw [← rm]; exact_mod_cast hkm
  have rqM : ((d : ℝ) + 1) * M / 2 ≤ q := by rw [rq]; linarith
  have rb : (b : ℝ) = k * (d + 1) - ((2 * j : ℕ) : ℝ) := by
    rw [hb, Nat.cast_sub P.hj]; push_cast; ring
  set Mi := min 1 (((k : ℝ) / M - 1) ^ 4) with hMi
  have hMi0 : 0 ≤ Mi := le_min zero_le_one (by positivity)
  have hMi1 : Mi ≤ 1 := min_le_left _ _
  have hg : (1 : ℝ) / 6 ≤ ((d : ℝ) - 1) / (2 * (d + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hgJ : Jn d h k j / 6 ≤ ((d : ℝ) - 1) / (2 * (d + 1)) * Jn d h k j := by
    have := mul_le_mul_of_nonneg_right hg hJ0; linarith
  -- both cases reduce to one estimate
  suffices key : ∃ A0 X : ℝ, 0 ≤ A0 ∧
      coef d q b ≤ A0 * (Lam d ^ q * exp (-X) * exp (mainT d q b)) ∧
      A0 * √((b : ℝ) + 1) * exp (-(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - X) ≤
        1704 * (exp (-(Jn d h k j / 24)) * exp (-(Jn d h k j / 24)) *
          exp (-(c / 10000000 * (M * Mi)))) by
    obtain ⟨A0, X, hA0, h0, hA⟩ := key
    have hT := term_bound hd P.hh P.hk2 P.hj hA1 hA0 h1 h0
    have s1 : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hLm : 0 ≤ Lam d ^ m := by positivity
    calc term d m h k j ≤ _ := hT
      _ = 972 * A1 / √((k : ℝ) + 1) * Lam d ^ m *
          (A0 * √((b : ℝ) + 1) * exp (-(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - X)) := by
          unfold Jn; ring
      _ ≤ 972 * A1 / √((k : ℝ) + 1) * Lam d ^ m *
          (1704 * (exp (-(Jn d h k j / 24)) * exp (-(Jn d h k j / 24)) *
            exp (-(c / 10000000 * (M * Mi))))) := by gcongr
      _ = _ := by ring
  by_cases hθ : 4 * b ≤ 3 * ((d + 1) * q)
  · -- the vacant labels are hit at moderate density
    refine ⟨120 / √(1 + min (b : ℝ) q), q * defi c d q b, by positivity,
      coef_sharp' hd hc.le H hq0 hθ, ?_⟩
    have hpre : 120 / √(1 + min (b : ℝ) q) * √((b : ℝ) + 1) ≤ 1704 := by
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hbq : (b : ℝ) ≤ 200 * q := by
        have h3 : (b : ℝ) ≤ k * (d + 1) := by
          rw [rb]; have : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
        have h4 : (k : ℝ) * (d + 1) ≤ 100 * M * (d + 1) := by gcongr
        linarith
      have hmin : (b : ℝ) + 1 ≤ 201 * (1 + min (b : ℝ) q) := by
        rcases le_total (b : ℝ) q with h3 | h3
        · rw [min_eq_left h3]; linarith
        · rw [min_eq_right h3]; linarith
      have hm0 : 0 ≤ min (b : ℝ) q := le_min hb0 rq0.le
      have s2 : 0 < √(1 + min (b : ℝ) q) := Real.sqrt_pos.mpr (by linarith)
      have h5 : √((b : ℝ) + 1) ≤ 14.2 * √(1 + min (b : ℝ) q) := by
        have e : (14.2 : ℝ) * √(1 + min (b : ℝ) q) = √(14.2 ^ 2 * (1 + min (b : ℝ) q)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [e]; apply Real.sqrt_le_sqrt; norm_num; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ s2]; linarith
    -- the deficit in `k`
    have hdef : c / 10000000 * (M * Mi) ≤ Jn d h k j / 24 + q * defi c d q b := by
      set ρ := |((2 * j : ℕ) : ℝ) - (k : ℝ) ^ 2 / M| with hρ
      set y := (b : ℝ) / q - 1 with hy
      have hρ0 : 0 ≤ ρ := abs_nonneg _
      have hdiff : (k : ℝ) / M - 1 = y + (((2 * j : ℕ) : ℝ) - (k : ℝ) ^ 2 / M) / q := by
        have e1 : (k : ℝ) * (d + 1) - (k : ℝ) ^ 2 / M = k / M * q := by
          rw [rq]; field_simp
        have e2 : ((k : ℝ) * (d + 1) - ((2 * j : ℕ) : ℝ)) / q - 1
            + (((2 * j : ℕ) : ℝ) - (k : ℝ) ^ 2 / M) / q
            = ((k : ℝ) * (d + 1) - (k : ℝ) ^ 2 / M) / q - 1 := by ring
        rw [hy, rb, e2, e1, mul_div_cancel_right₀ _ rq0.ne']
      have hMq : (M : ℝ) ≤ q := by nlinarith
      have hx : |(k : ℝ) / M - 1| ≤ |y| + ρ / M := by
        rw [hdiff]
        refine (abs_add_le _ _).trans ?_
        gcongr
        rw [abs_div, abs_of_pos rq0]
        gcongr
      have h3 := min_quartic hx (by positivity)
      have h4 := quad_quartic (a := 10000) (Nat.cast_nonneg (α := ℝ) (2 * j)) P.r0_pos rM0
        (by norm_num) (P.r0_le hk100)
      have h5 := h4.trans P.J_quad
      rw [← hρ] at h5
      have h6 : M / 2 * (c * min 1 (y ^ 4)) ≤ q * defi c d q b := by
        unfold defi
        rw [← hy]
        have h7 : (q : ℝ) * (c / (d + 1) * min 1 (y ^ 4))
            = q / (d + 1) * (c * min 1 (y ^ 4)) := by ring
        rw [h7]
        have h8 : (M : ℝ) / 2 ≤ q / (d + 1) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h9 : 0 ≤ min 1 (y ^ 4) := le_min zero_le_one (by positivity)
        gcongr
      have h9 : 0 ≤ min 1 (y ^ 4) := le_min zero_le_one (by positivity)
      have h10 : 0 ≤ min 1 ((ρ / M) ^ 4) := le_min zero_le_one (by positivity)
      have h11 : c / 10000000 * (M * Mi) ≤
          c / 10000000 * (M * (8 * min 1 (y ^ 4) + 8 * min 1 ((ρ / M) ^ 4))) := by gcongr
      have h12 : c * (M * min 1 ((ρ / M) ^ 4)) ≤ 1 * (M * min 1 ((ρ / M) ^ 4)) := by gcongr
      have h13 : 0 ≤ M * (c * min 1 (y ^ 4)) := by positivity
      have h14 : 0 ≤ M * min 1 ((ρ / M) ^ 4) := by positivity
      norm_num at h5
      linarith
    have hexp : -(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - q * defi c d q b ≤
        -(Jn d h k j / 24) + -(Jn d h k j / 24) + -(c / 10000000 * (M * Mi)) := by linarith
    calc 120 / √(1 + min (b : ℝ) q) * √((b : ℝ) + 1) *
          exp (-(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - q * defi c d q b)
        ≤ 1704 * exp (-(Jn d h k j / 24) + -(Jn d h k j / 24) + -(c / 10000000 * (M * Mi))) := by
          gcongr
      _ = _ := by rw [exp_add, exp_add]
  · -- most vacant labels are hit: the exponent is of order `L`
    have hbDq : b ≤ (d + 1) * q := by
      have h3 : (d + 1) * q + (d + 1) * k = 2 * h := by
        rw [← mul_add, hq, Nat.sub_add_cancel (by omega), mul_comm, P.hh]
      have h4 : 2 * (k * (d + 1)) ≤ 2 * h := by exact_mod_cast b2
      have h5 : k * (d + 1) = (d + 1) * k := mul_comm _ _
      omega
    refine ⟨1, 0, zero_le_one, ?_, ?_⟩
    · rw [neg_zero, exp_zero, mul_one, one_mul]
      exact coef_crude hd hc.le H hbDq
    set L : ℝ := ((2 * h : ℕ) : ℝ) with hL
    have hfar : L / 32 ≤ Jn d h k j := by
      refine J_lower_far b1 b2 (Nat.cast_nonneg _) b3 ?_
      have h3 : 3 * (((d : ℝ) + 1) * q) ≤ 4 * b := by
        have : 3 * ((d + 1) * q) ≤ 4 * b := by omega
        exact_mod_cast this
      have h4 : L - ((k * (d + 1) : ℕ) : ℝ) = (d + 1) * q := by
        rw [hL, P.rL, rq]; push_cast; ring
      have h5 : ((k * (d + 1) : ℕ) : ℝ) - ((2 * j : ℕ) : ℝ) = b := by rw [rb]; push_cast; ring
      rw [h4, h5]; linarith
    have hL9 : 9 * (M : ℝ) ≤ L := by
      rw [hL, P.rL]
      have : (9 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
      gcongr
    have hL0 : 0 < L := by linarith
    have hpre : √((b : ℝ) + 1) * exp (-(Jn d h k j / 24)) ≤ 1704 := by
      have hbL : (b : ℝ) ≤ L := by
        rw [rb]; push_cast at b2 ⊢
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have : (0 : ℝ) ≤ k * (d + 1) := by positivity
        linarith
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have h3 : √((b : ℝ) + 1) ≤ L + 1 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have h4 : exp (-(Jn d h k j / 24)) ≤ exp (-(L / 768)) := by
        apply exp_le_exp.mpr; linarith
      have h5 : L + 1 ≤ 768 * exp (L / 768) := by
        have := add_one_le_exp (L / 768); linarith
      calc √((b : ℝ) + 1) * exp (-(Jn d h k j / 24)) ≤ (L + 1) * exp (-(L / 768)) := by gcongr
        _ ≤ 768 * exp (L / 768) * exp (-(L / 768)) := by gcongr
        _ = 768 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        _ ≤ 1704 := by norm_num
    have hdef : c / 10000000 * (M * Mi) ≤ Jn d h k j / 24 := by
      have h3 : c / 10000000 * (M * Mi) ≤ 1 / 10000000 * (M * 1) := by gcongr
      linarith
    have hexp : -(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - 0 ≤
        -(Jn d h k j / 24) + (-(Jn d h k j / 24) + -(Jn d h k j / 24)
          + -(c / 10000000 * (M * Mi))) := by linarith
    calc 1 * √((b : ℝ) + 1) * exp (-(((d : ℝ) - 1) / (2 * (d + 1))) * Jn d h k j - 0)
        ≤ 1 * √((b : ℝ) + 1) * exp (-(Jn d h k j / 24) + (-(Jn d h k j / 24) + -(Jn d h k j / 24)
          + -(c / 10000000 * (M * Mi)))) := by gcongr
      _ = (√((b : ℝ) + 1) * exp (-(Jn d h k j / 24))) * (exp (-(Jn d h k j / 24)) *
          exp (-(Jn d h k j / 24)) * exp (-(c / 10000000 * (M * Mi)))) := by
          rw [exp_add, exp_add, exp_add]; ring
      _ ≤ _ := by gcongr

end CriticalMixing.HCLower
