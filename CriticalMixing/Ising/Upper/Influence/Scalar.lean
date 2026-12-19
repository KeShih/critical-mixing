import CriticalMixing.Ising.Upper.Recursion.Cubic

/-!
# Scalar facts for the side branches

* `phi b y = (1 - y²) / (1 - b² y²)` from `Recursion/Derivative.lean` is 4-Lipschitz on `[-1, 1]`, decreasing in
  `y²`, and `1 - phi b (b ^ l) ≤ b ^ l`.
* `msgf b v = artanh (b tanh v)` is the message sent by a free node with half-log-odds `v`.
  `contract_step` is the decay `D_n² n ≤ 32` under the cubic contraction.
* `prod_phi`: the telescoping product, and `alpha_ge`: the total loss per step.
-/

noncomputable section

open Finset

namespace CriticalMixing.IsingUpper.Influence

/-! ### The derivative factor -/

theorem den_pos {b y : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) :
    3 / 4 ≤ 1 - b ^ 2 * y ^ 2 := by
  have h1 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).2 hy
  have h2 : b ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg y, sq_nonneg b]

theorem phi_nonneg {b y : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) : 0 ≤ phi b y := by
  have h1 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).2 hy
  exact div_nonneg (by linarith) (by linarith [den_pos hb0 hb hy])

theorem phi_le_one {b y : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) : phi b y ≤ 1 := by
  have h0 := den_pos hb0 hb hy
  rw [phi, div_le_one (by linarith)]
  have h1 : b ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg y)]

theorem phi_sub {b y z : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    phi b y - phi b z = (1 - b ^ 2) * (z ^ 2 - y ^ 2) /
      ((1 - b ^ 2 * y ^ 2) * (1 - b ^ 2 * z ^ 2)) := by
  have h1 := den_pos hb0 hb hy
  have h2 := den_pos hb0 hb hz
  rw [phi, phi, div_sub_div _ _ (by linarith) (by linarith)]
  congr 1; ring

/-- The factor decreases in the size of the magnetization. -/
theorem phi_anti {b y z : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : z ^ 2 ≤ y ^ 2) : phi b y ≤ phi b z := by
  have h1 := den_pos hb0 hb hy
  have h2 := den_pos hb0 hb hz
  have h3 := phi_sub hb0 hb hy hz
  have h4 : (1 - b ^ 2) * (z ^ 2 - y ^ 2) / ((1 - b ^ 2 * y ^ 2) * (1 - b ^ 2 * z ^ 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  linarith

theorem phi_lip {b y z : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |phi b y - phi b z| ≤ 4 * |y - z| := by
  have h1 := den_pos hb0 hb hy
  have h2 := den_pos hb0 hb hz
  have hP : 9 / 16 ≤ (1 - b ^ 2 * y ^ 2) * (1 - b ^ 2 * z ^ 2) := by nlinarith
  rw [phi_sub hb0 hb hy hz, abs_div, abs_of_pos (by linarith : 0 < (1 - b ^ 2 * y ^ 2) * _),
    div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - b ^ 2)]
  have h3 : |z ^ 2 - y ^ 2| ≤ 2 * |y - z| := by
    rw [show z ^ 2 - y ^ 2 = (z + y) * (z - y) by ring, abs_mul, abs_sub_comm y z]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have h4 : (1 - b ^ 2) * |z ^ 2 - y ^ 2| ≤ 1 * (2 * |y - z|) :=
    mul_le_mul (by nlinarith) h3 (abs_nonneg _) (by norm_num)
  nlinarith [abs_nonneg (y - z)]

theorem phi_neg (b y : ℝ) : phi b (-y) = phi b y := by simp [phi]

/-- The loss at distance `l` from a single pin. -/
theorem one_sub_phi_pow_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (l : ℕ) :
    1 - phi b (b ^ l) ≤ b ^ l := by
  have hl0 : 0 ≤ b ^ l := pow_nonneg hb0 l
  have hl1 : b ^ l ≤ 1 := pow_le_one₀ hb0 (by linarith)
  have hy : |b ^ l| ≤ 1 := by rwa [abs_of_nonneg hl0]
  have h := den_pos hb0 hb hy
  rw [phi, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  set y := b ^ l
  nlinarith [mul_nonneg hl0 hl0, mul_nonneg (sq_nonneg b) (sq_nonneg y),
    mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ 1 - y)]

/-! ### Messages -/

/-- The message of a free node with half-log-odds `v`. -/
def msgf (b v : ℝ) : ℝ := Real.artanh (b * Real.tanh v)

theorem abs_mul_lt {b m : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hm : |m| ≤ 1) : |b * m| < 1 := by
  rw [abs_mul, abs_of_nonneg hb0]; nlinarith [abs_nonneg m]

theorem tanh_msgf {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (v : ℝ) :
    Real.tanh (msgf b v) = b * Real.tanh v := by
  have h := abs_lt.1 (abs_mul_lt hb0 hb (Real.abs_tanh_lt_one v).le)
  exact Real.tanh_artanh ⟨h.1, h.2⟩

theorem artanh_neg' {x : ℝ} (hx : |x| < 1) : Real.artanh (-x) = -Real.artanh x := by
  have h := abs_lt.1 hx
  have h1 := Real.artanh_tanh (-Real.artanh x)
  rwa [Real.tanh_neg, Real.tanh_artanh ⟨h.1, h.2⟩] at h1

theorem msgf_neg {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (v : ℝ) : msgf b (-v) = -msgf b v := by
  rw [msgf, Real.tanh_neg, mul_neg, artanh_neg' (abs_mul_lt hb0 hb (Real.abs_tanh_lt_one v).le)]
  rfl

theorem tanh_mono' {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  by_contra h'
  have h1 := Real.artanh_lt_artanh (Real.neg_one_lt_tanh b) (Real.tanh_lt_one a) (not_le.1 h')
  rw [Real.artanh_tanh, Real.artanh_tanh] at h1
  linarith

theorem msgf_mono {b v w : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (h : v ≤ w) : msgf b v ≤ msgf b w :=
  Real.artanh_le_artanh (abs_lt.1 (abs_mul_lt hb0 hb (Real.abs_tanh_lt_one v).le)).1
    (abs_lt.1 (abs_mul_lt hb0 hb (Real.abs_tanh_lt_one w).le)).2
    (mul_le_mul_of_nonneg_left (tanh_mono' h) hb0)

theorem msgf_nonneg {b v : ℝ} (hb0 : 0 ≤ b) (hv : 0 ≤ v) : 0 ≤ msgf b v :=
  Real.artanh_nonneg (mul_nonneg hb0 (by simpa using tanh_mono' hv))

theorem abs_artanh_le {b m : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (hm : |m| ≤ 1) :
    |Real.artanh (b * m)| ≤ Real.artanh b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  have h3 := abs_lt.1 (abs_mul_lt hb0 hb hm)
  have e : -Real.artanh b = Real.artanh (-b) :=
    (artanh_neg' (by rw [abs_of_nonneg hb0]; linarith)).symm
  rw [abs_le, e]
  exact ⟨Real.artanh_le_artanh (by linarith) h3.2 (by nlinarith),
    Real.artanh_le_artanh h3.1 (by linarith) (by nlinarith)⟩

theorem abs_msgf_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (v : ℝ) :
    |msgf b v| ≤ Real.artanh b := abs_artanh_le hb0 hb (Real.abs_tanh_lt_one v).le

theorem artanh_le_two_mul {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) : Real.artanh b ≤ 2 * b := by
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have h1 : (0 : ℝ) < 1 - b := by linarith
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + b) / (1 - b) by positivity)
  have h3 : (1 + b) / (1 - b) - 1 ≤ 4 * b := by
    rw [sub_le_iff_le_add, div_le_iff₀ h1]; nlinarith
  linarith

/-- The cubic contraction for messages, with `d = b⁻¹`. -/
theorem msgf_cubic {d : ℝ} (hd : 2 ≤ d) (v w : ℝ) :
    d * |msgf d⁻¹ v - msgf d⁻¹ w| + (d * |msgf d⁻¹ v - msgf d⁻¹ w|) ^ 3 / 16 ≤ |v - w| := by
  have h := cubic_contraction hd (Real.abs_tanh_lt_one v) (Real.abs_tanh_lt_one w)
  rwa [Real.artanh_tanh, Real.artanh_tanh] at h

theorem msgf_lip {d : ℝ} (hd : 2 ≤ d) (v w : ℝ) :
    |msgf d⁻¹ v - msgf d⁻¹ w| ≤ d⁻¹ * |v - w| := by
  have h := msgf_cubic hd v w
  have h1 : 0 ≤ (d * |msgf d⁻¹ v - msgf d⁻¹ w|) ^ 3 / 16 := by positivity
  rw [le_inv_mul_iff₀ (by linarith)]
  linarith

theorem tanh_lip (v w : ℝ) : |Real.tanh v - Real.tanh w| ≤ |v - w| := by
  have h := abs_sub_le_artanh (Real.abs_tanh_lt_one v) (Real.abs_tanh_lt_one w)
  rwa [Real.artanh_tanh, Real.artanh_tanh] at h

/-- One step of the decay `D_n ^ 2 * n ≤ 32`. The bound `D ≤ 4` is needed for the first steps. -/
theorem contract_step {D δ : ℝ} {n : ℕ} (hD : 0 ≤ D) (hD4 : D ≤ 4) (h : D + D ^ 3 / 16 ≤ δ)
    (hδ : δ ^ 2 * n ≤ 32) : D ^ 2 * ((n : ℝ) + 1) ≤ 32 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (D + D ^ 3 / 16) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have h2 : (D + D ^ 3 / 16) ^ 2 * n ≤ 32 := (mul_le_mul_of_nonneg_right h1 hn).trans hδ
  set x := D ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg D
  have hx16 : x ≤ 16 := by rw [hx]; nlinarith
  have h3 : x * n * (1 + x / 16) ^ 2 ≤ 32 := by
    refine le_trans (le_of_eq ?_) h2
    rw [hx]; ring
  -- if `x (n + 1) > 32` then `x n (1 + x / 16) ^ 2 ≥ (32 - x) (1 + x / 16) ^ 2 > 32`
  by_contra hc
  rw [not_le] at hc
  have h4 : 32 - x ≤ x * n := by linarith
  have h5 : (32 - x) * (1 + x / 16) ^ 2 ≤ 32 :=
    (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans h3
  have hxpos : 0 < x := by
    rcases hx0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hc; norm_num at hc
  have h6 : x ^ 2 ≤ 256 := by nlinarith
  have h7 : x * x ^ 2 ≤ x * 256 := mul_le_mul_of_nonneg_left h6 hx0
  nlinarith

/-! ### The telescoping product -/

theorem prod_phi {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ∏ s ∈ range n, phi b (b ^ (j + s)) = (1 - b ^ (2 * j)) / (1 - b ^ (2 * (j + n))) := by
  have hpos : ∀ k, 1 ≤ k → 0 < 1 - b ^ (2 * k) := fun k hk => by
    have : b ^ (2 * k) ≤ b ^ 1 := pow_le_pow_of_le_one hb0 (by linarith) (by omega)
    rw [pow_one] at this; linarith
  induction n with
  | zero => simp [div_self (hpos j hj).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, phi, ← pow_mul, ← pow_add,
      show (j + n) * 2 = 2 * (j + n) by ring, show 2 + 2 * (j + n) = 2 * (j + (n + 1)) by ring,
      div_mul_div_comm, mul_comm (1 - b ^ (2 * j)),
      mul_div_mul_left _ _ (hpos (j + n) (by omega)).ne']

/-- The loss from one pin at distance `j` from the path, when losses are counted up to distance `L`. -/
def kap (b : ℝ) (L j : ℕ) : ℝ := b ^ (2 * j) - b ^ (2 * (L + 1))

theorem kap_nonneg {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) {L j : ℕ} (hj : j ≤ L) :
    0 ≤ kap b L j :=
  sub_nonneg.2 (pow_le_pow_of_le_one hb0 (by linarith) (by omega))

theorem kap_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) (L j : ℕ) : kap b L j ≤ 1 := by
  have h1 : b ^ (2 * j) ≤ 1 := pow_le_one₀ hb0 (by linarith)
  have h2 : 0 ≤ b ^ (2 * (L + 1)) := pow_nonneg hb0 _
  unfold kap; linarith

theorem prod_phi_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) {L j : ℕ} (hj : 1 ≤ j) (hL : j ≤ L) :
    ∏ s ∈ range (L + 1 - j), phi b (b ^ (j + s)) ≤ 1 - kap b L j := by
  rw [prod_phi hb0 hb hj, show j + (L + 1 - j) = L + 1 by omega]
  have h1 : b ^ (2 * (L + 1)) ≤ b ^ 1 := pow_le_pow_of_le_one hb0 (by linarith) (by omega)
  rw [pow_one] at h1
  have h2 : b ^ (2 * (L + 1)) ≤ b ^ (2 * j) := pow_le_pow_of_le_one hb0 (by linarith) (by omega)
  have h3 : 0 ≤ b ^ (2 * (L + 1)) := pow_nonneg hb0 _
  rw [div_le_iff₀ (by linarith), kap]
  nlinarith

/-- The total loss per step of the path from the branches of length at most `L`. -/
def alph (d : ℕ) (L : ℕ) : ℝ := ∑ j ∈ Icc 1 L, ((d : ℝ) - 1) * (d : ℝ) ^ (j - 1) * kap (d : ℝ)⁻¹ L j

theorem sum_side (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (L : ℕ) :
    ∑ j ∈ Icc 1 L, ((d : ℝ) - 1) * (d : ℝ) ^ (j - 1) * (((d : ℝ)⁻¹) ^ (2 * j) - q) =
      (d : ℝ)⁻¹ * (1 - ((d : ℝ)⁻¹) ^ L) - q * ((d : ℝ) ^ L - 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    have e : (d : ℝ) ^ L * ((d : ℝ)⁻¹) ^ (2 * (L + 1)) = ((d : ℝ)⁻¹) ^ (L + 2) := by
      rw [show 2 * (L + 1) = L + (L + 2) by ring, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hd'.ne', one_pow, one_mul]
    have e2 : ((d : ℝ) - 1) * (d : ℝ) ^ L * (((d : ℝ)⁻¹) ^ (2 * (L + 1)) - q) =
        ((d : ℝ) - 1) * ((d : ℝ) ^ L * ((d : ℝ)⁻¹) ^ (2 * (L + 1))) -
          q * (((d : ℝ) - 1) * (d : ℝ) ^ L) := by ring
    rw [e2, e, pow_succ, pow_succ, pow_succ]
    field_simp
    ring

/-- The side branches recover the factor `1 + d⁻¹` up to the truncation. -/
theorem alph_ge {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    (d : ℝ)⁻¹ - 2 * ((d : ℝ)⁻¹) ^ (L + 1) ≤ alph d L := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := sum_side d hd (((d : ℝ)⁻¹) ^ (2 * (L + 1))) L
  have e : alph d L = (d : ℝ)⁻¹ * (1 - ((d : ℝ)⁻¹) ^ L) -
      ((d : ℝ)⁻¹) ^ (2 * (L + 1)) * ((d : ℝ) ^ L - 1) := by rw [← h]; rfl
  have e1 : ((d : ℝ)⁻¹) ^ (2 * (L + 1)) * (d : ℝ) ^ L = ((d : ℝ)⁻¹) ^ (L + 2) := by
    rw [show 2 * (L + 1) = (L + 2) + L by ring, pow_add, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by linarith), one_pow, mul_one]
  have h0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : ((d : ℝ)⁻¹) ^ (L + 2) ≤ ((d : ℝ)⁻¹) ^ (L + 1) :=
    pow_le_pow_of_le_one h0 h1 (by omega)
  have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * (L + 1)) := by positivity
  have h4 : ((d : ℝ)⁻¹) ^ (L + 1) = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ L := by rw [pow_succ]; ring
  have h5 : ((d : ℝ)⁻¹) ^ (2 * (L + 1)) * ((d : ℝ) ^ L - 1) =
      ((d : ℝ)⁻¹) ^ (L + 2) - ((d : ℝ)⁻¹) ^ (2 * (L + 1)) := by rw [mul_sub, e1, mul_one]
  rw [e, h5, mul_sub, mul_one, ← h4]
  linarith

theorem alph_nonneg {d : ℕ} (hd : 2 ≤ d) (L : ℕ) : 0 ≤ alph d L := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  refine Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by linarith) (by positivity)) ?_
  exact kap_nonneg (by positivity) hb (Finset.mem_Icc.1 hj).2

theorem alph_le_one {d : ℕ} (hd : 2 ≤ d) (L : ℕ) : alph d L ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := sum_side d hd (((d : ℝ)⁻¹) ^ (2 * (L + 1))) L
  have e : alph d L = (d : ℝ)⁻¹ * (1 - ((d : ℝ)⁻¹) ^ L) -
      ((d : ℝ)⁻¹) ^ (2 * (L + 1)) * ((d : ℝ) ^ L - 1) := by rw [← h]; rfl
  have h0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : 0 ≤ ((d : ℝ)⁻¹) ^ L := by positivity
  have h3 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * (L + 1)) := by positivity
  have h4 : (1 : ℝ) ≤ (d : ℝ) ^ L := one_le_pow₀ (by linarith)
  rw [e]
  nlinarith [mul_nonneg h0 h2, mul_nonneg h3 (by linarith : (0 : ℝ) ≤ (d : ℝ) ^ L - 1)]

end CriticalMixing.IsingUpper.Influence
