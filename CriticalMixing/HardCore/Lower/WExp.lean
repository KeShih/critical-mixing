import CriticalMixing.HardCore.Lower.Taylor

/-!
# The exponent of the first moment near the critical counts

`phiM d k l` is `m` times the first-moment rate at counts `k, l`, where `m = (d+1) M`. Near `k = l = M` it is
within a constant of `m log Λ` in the window used for the lower bound.
-/

noncomputable section

open Real

namespace CriticalMixing.HCLower

/-- The rate in terms of the densities `x, y` of the two sides. -/
def phi (d : ℕ) (x y : ℝ) : ℝ :=
  -ell x - ell y + d * (ell (1 - x) + ell (1 - y)) - (d + 1) * ell (1 - x - y) + (x + y) * log (lam d)

variable {d : ℕ}

lemma ell_scale {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ 1 + t) :
    ell (c * (1 + t)) = c * (xi t + t) + (1 + t) * (c * log c) := by
  rw [ell_mul hc ht]; unfold xi ell; ring

lemma log_lam (hd : 2 ≤ d) : log (lam d) = d * log d - (d + 1) * log ((d : ℝ) - 1) := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  unfold lam
  rw [log_div (by positivity) (by positivity), log_pow, log_pow]; push_cast; ring

lemma log_Lam (hd : 2 ≤ d) :
    log (Lam d) = 2 * d * log d - (d + 1) * log ((d : ℝ) - 1) - (d - 1) * log ((d : ℝ) + 1) := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  unfold Lam
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast; ring

/-- Exact expansion of the rate around the critical point: the linear terms cancel. -/
lemma phi_expand (hd : 2 ≤ d) {α β : ℝ} (ha : 0 ≤ 1 + α) (hb : 0 ≤ 1 + β) (ha' : α ≤ d) (hb' : β ≤ d)
    (hab : α + β ≤ (d : ℝ) - 1) :
    (d + 1) * phi d ((1 + α) / (d + 1)) ((1 + β) / (d + 1)) =
      (d + 1) * log (Lam d) - (xi α + xi β) + (d : ℝ) ^ 2 * (xi (-α / d) + xi (-β / d))
        - (d + 1) * (d - 1) * xi (-(α + β) / (d - 1)) := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have e1 : ∀ t : ℝ, (1 + t) / ((d : ℝ) + 1) = 1 / (d + 1) * (1 + t) := fun t => by ring
  have e2 : ∀ t : ℝ, 1 - (1 + t) / ((d : ℝ) + 1) = d / (d + 1) * (1 + -t / d) := fun t => by
    field_simp; ring
  have e3 : 1 - (1 + α) / ((d : ℝ) + 1) - (1 + β) / (d + 1)
      = (d - 1) / (d + 1) * (1 + -(α + β) / (d - 1)) := by
    have := h1.ne'
    field_simp; ring
  have p2 : ∀ t : ℝ, t ≤ d → 0 ≤ 1 + -t / d := fun t ht => by
    have : t / d ≤ 1 := by rw [div_le_one h0]; exact ht
    have e : -t / (d : ℝ) = -(t / d) := by ring
    rw [e]; linarith
  have p3 : 0 ≤ 1 + -(α + β) / ((d : ℝ) - 1) := by
    have : (α + β) / ((d : ℝ) - 1) ≤ 1 := by rw [div_le_one h1]; exact hab
    have e : -(α + β) / ((d : ℝ) - 1) = -((α + β) / (d - 1)) := by ring
    rw [e]; linarith
  have l1 : log (1 / ((d : ℝ) + 1)) = -log ((d : ℝ) + 1) := by rw [one_div, log_inv]
  have l2 : log ((d : ℝ) / (d + 1)) = log d - log ((d : ℝ) + 1) := log_div h0.ne' hD.ne'
  have l3 : log (((d : ℝ) - 1) / (d + 1)) = log ((d : ℝ) - 1) - log ((d : ℝ) + 1) :=
    log_div h1.ne' hD.ne'
  unfold phi
  rw [e3, e2 α, e2 β, ell_scale (by positivity) (p2 α ha'), ell_scale (by positivity) (p2 β hb'),
    ell_scale (by positivity) p3, e1 α, e1 β, ell_scale (by positivity) ha,
    ell_scale (by positivity) hb, l1, l2, l3, log_lam hd, log_Lam hd]
  have h1' := h1.ne'
  field_simp
  ring

/-- **The rate in the window.** With `α = p`, `β = -p + q`, `q ≥ 0` the loss is quartic in `p` and quadratic
in `q`. -/
lemma phi_window (hd : 2 ≤ d) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (hq : 0 ≤ q) (hq' : q ≤ p) :
    (d + 1) * log (Lam d) - (2 * p ^ 4 + 6 * q ^ 2) ≤
      (d + 1) * phi d ((1 + p) / (d + 1)) ((1 + (-p + q)) / (d + 1)) := by
  have h2 := two_le_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (d : ℝ) := by linarith
  set β := -p + q with hβ
  have hβ1 : -(1 / 4) ≤ β := by linarith
  have hβ2 : β ≤ 0 := by linarith
  rw [phi_expand hd (by linarith) (by linarith) (by linarith) (by linarith) (by rw [hβ]; linarith)]
  have hs : p + β = q := by rw [hβ]; ring
  rw [hs]
  have small : ∀ t : ℝ, |t| ≤ 1 / 4 → -t / (d : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro t ht
    have : |-t / (d : ℝ)| ≤ 1 / 4 := by
      rw [abs_div, abs_neg, abs_of_pos h0]
      exact (div_le_self (abs_nonneg t) (by linarith)).trans ht
    have := abs_le.mp this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have u1 := xi_upper (t := p) ⟨by linarith, by linarith⟩
  have u2 := xi_upper (t := β) ⟨by linarith, by linarith⟩
  have v1 := xi_lower (small p (abs_le.mpr ⟨by linarith, hp'⟩))
  have v2 := xi_lower (small β (abs_le.mpr ⟨hβ1, by linarith⟩))
  have hq1 : -q / ((d : ℝ) - 1) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    have h3 : q / ((d : ℝ) - 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ h1]; nlinarith
    have h4 : 0 ≤ q / ((d : ℝ) - 1) := by positivity
    have e : -q / ((d : ℝ) - 1) = -(q / (d - 1)) := by ring
    rw [e]; constructor <;> linarith
  have v3 := xi_quad hq1
  -- the last term costs at most `6 q²`
  have w3 : ((d : ℝ) + 1) * (d - 1) * xi (-q / (d - 1)) ≤ 3 * q ^ 2 := by
    have h3 : ((d : ℝ) + 1) * (d - 1) * xi (-q / (d - 1)) ≤ (d + 1) * (d - 1) * (-q / (d - 1)) ^ 2 := by
      gcongr
    have e : ((d : ℝ) + 1) * (d - 1) * (-q / (d - 1)) ^ 2 = (d + 1) / (d - 1) * q ^ 2 := by
      have := h1.ne'
      field_simp
    have h4 : ((d : ℝ) + 1) / (d - 1) ≤ 3 := by rw [div_le_iff₀ h1]; linarith
    have h5 : ((d : ℝ) + 1) / (d - 1) * q ^ 2 ≤ 3 * q ^ 2 := by gcongr
    linarith
  have w : (d : ℝ) ^ 2 * (xi (-p / d) + xi (-β / d)) ≥
      (p ^ 2 + β ^ 2) / 2 + (p ^ 3 + β ^ 3) / (6 * d) := by
    have e : (p ^ 2 + β ^ 2) / 2 + (p ^ 3 + β ^ 3) / (6 * d)
        = (d : ℝ) ^ 2 * (((-p / d) ^ 2 / 2 - (-p / d) ^ 3 / 6) + ((-β / d) ^ 2 / 2 - (-β / d) ^ 3 / 6)) := by
      field_simp; ring
    rw [ge_iff_le, e]; gcongr
  -- the cubic terms have the right sign
  have hcub : 0 ≤ p ^ 3 + β ^ 3 := by
    have e : p ^ 3 + β ^ 3 = q * (p ^ 2 - p * β + β ^ 2) := by rw [hβ]; ring
    have h3 : 0 ≤ p ^ 2 - p * β + β ^ 2 := by nlinarith
    rw [e]; positivity
  have hcub' : 0 ≤ (p ^ 3 + β ^ 3) / (6 * (d : ℝ)) := by positivity
  have hβ4 : β ^ 4 ≤ p ^ 4 := by
    have h3 : β ^ 2 ≤ p ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith [sq_nonneg β, sq_nonneg p]
  linarith [sq_nonneg q]

end CriticalMixing.HCLower
