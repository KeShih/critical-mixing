import CriticalMixing.Ising.Upper.Cost.Channel
import Mathlib.Tactic.LinearCombination

/-!
# The observation of one edge

For `t ∈ [0, 1)` and an edge `uv`, the sign `y` is observed with likelihood
`obs t u v y σ = (1 + y (t / 2) (X_u + signJ X_v)) / 2`. This lowers the magnitude of the coupling by
`lam t = - log (1 - t ^ 2) / 4` and adds fields `y (shift t)` and `signJ y (shift t)` at `u` and `v`, see `pinWeight_obs`.
`dev_obs` bounds the mean discrepancy by those after the observation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean discrepancy at `i` between an unnormalized input `ξ` and the reference law `π`. -/
def dev (ξ π : (V → Bool) → ℝ) (i : V) : ℝ := ∑ σ, ξ σ * (spin (σ i) - smean π i)

/-- The likelihood of the sign `y`. -/
def obs [Interaction] (t : ℝ) (u v : V) (y : Bool) (σ : V → Bool) : ℝ :=
  (1 + spin y * (t / 2) * (spin (σ u) + signJ * spin (σ v))) / 2

/-- The loss of coupling in one observation. -/
def lam (t : ℝ) : ℝ := -Real.log (1 - t ^ 2) / 4

/-- The field added by one observation. -/
def shift (t : ℝ) : ℝ := Real.log ((1 + t) / (1 - t)) / 4

theorem obs_nonneg [Interaction] {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (u v : V) (y : Bool) (σ : V → Bool) :
    0 ≤ obs t u v y σ := by
  unfold obs
  rcases signJ_cases with he | he <;> rw [he] <;>
    cases y <;> cases σ u <;> cases σ v <;> simp [spin] <;> linarith

theorem obs_sum [Interaction] (t : ℝ) (u v : V) (σ : V → Bool) : ∑ y, obs t u v y σ = 1 := by
  simp [obs, spin]; ring

/-- The likelihood is an exponential of a field and a coupling. -/
theorem obs_eq_exp [Interaction] {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (u v : V) (y : Bool) (σ : V → Bool) :
    obs t u v y σ = Real.exp (-lam t) / 2 *
      Real.exp (-lam t * (spin (σ u) * (signJ * spin (σ v))) +
        spin y * shift t * (spin (σ u) + signJ * spin (σ v))) := by
  have a1 : 0 < 1 + t := by linarith
  have a2 : 0 < 1 - t := by linarith
  have e1 : Real.exp (2 * shift t - 2 * lam t) = 1 + t := by
    rw [shift, lam, show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.log_mul a1.ne' a2.ne',
      Real.log_div a1.ne' a2.ne']
    ring_nf
    exact Real.exp_log a1
  have e2 : Real.exp (-(2 * shift t) - 2 * lam t) = 1 - t := by
    rw [shift, lam, show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.log_mul a1.ne' a2.ne',
      Real.log_div a1.ne' a2.ne']
    ring_nf
    exact Real.exp_log a2
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  unfold obs
  congr 1
  obtain ⟨b, hb⟩ : ∃ b, signJ * spin (σ v) = spin b := by
    rcases signJ_cases with he | he
    · exact ⟨σ v, by rw [he, one_mul]⟩
    · exact ⟨!(σ v), by rw [he, neg_one_mul, spin_not]⟩
  rw [hb]
  cases y <;> cases σ u <;> cases b <;> simp only [spin, ite_true, Bool.false_eq_true, ite_false]
  · rw [show 1 + -1 * (t / 2) * (-1 + -1) = 1 + t by ring, ← e1]; congr 1; ring
  · simp
  · simp
  · rw [show 1 + -1 * (t / 2) * (1 + 1) = 1 - t by ring, ← e2]; congr 1; ring
  · rw [show 1 + 1 * (t / 2) * (-1 + -1) = 1 - t by ring, ← e2]; congr 1; ring
  · simp
  · simp
  · rw [show 1 + 1 * (t / 2) * (1 + 1) = 1 + t by ring, ← e1]; congr 1; ring

section

variable {J J' : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

/-- The field after the sign `y`. -/
def obsField [Interaction] (t : ℝ) (u v : V) (g : V → ℝ) (y : Bool) (i : V) : ℝ :=
  g i + spin y * shift t * ((if i = u then 1 else 0) + if i = v then signJ else 0)

theorem energy_change {l : ℝ} {u v : V} (huv : G.Adj u v)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - l) (σ : V → Bool) :
    energy J' G σ = energy J G σ - l * (spin (σ u) * spin (σ v)) := by
  classical
  unfold energy
  have hm : s(u, v) ∈ G.edgeFinset := by simpa using huv
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun e => J e * bond σ e) hm, h2,
    Finset.sum_congr rfl fun e he => by rw [h1 e (Finset.ne_of_mem_erase he)]]
  simp only [bond, Sym2.lift_mk]
  ring

/-- The weight after the observation, up to a constant. -/
theorem pinWeight_obs [Interaction] {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) {u v : V} (huv : G.Adj u v)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - signJ * lam t) (y : Bool)
    (σ : V → Bool) : obs t u v y σ * pinWeight J G S τ g σ =
      Real.exp (-lam t) / 2 * pinWeight J' G S τ (obsField t u v g y) σ := by
  unfold pinWeight
  split_ifs with h
  · rw [obs_eq_exp h0 ht, energy_change huv h1 h2, mul_assoc, ← Real.exp_add]
    congr 2
    have : ∑ i, obsField t u v g y i * spin (σ i) =
        ∑ i, g i * spin (σ i) + spin y * shift t * (spin (σ u) + signJ * spin (σ v)) := by
      simp only [obsField, add_mul, Finset.sum_add_distrib, mul_add, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
      ring
    rw [this]; ring
  · simp

/-- The mean of a spin after the observation. -/
theorem smean_obs [Interaction] {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) {u v : V} (huv : G.Adj u v)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - signJ * lam t) (y : Bool) (i : V) :
    smean (pinLaw J' G S τ (obsField t u v g y)) i =
      (∑ σ, pinLaw J G S τ g σ * obs t u v y σ * spin (σ i)) /
        ∑ σ, pinLaw J G S τ g σ * obs t u v y σ := by
  set w := pinWeight J G S τ g with hw
  set w' := pinWeight J' G S τ (obsField t u v g y) with hw'
  have hZ : 0 < ∑ σ, w σ := sum_pinWeight_pos
  have hZ' : 0 < ∑ σ, w' σ := sum_pinWeight_pos
  set k := Real.exp (-lam t) / 2 with hk
  have hk0 : 0 < k := by positivity
  have e : ∀ σ, pinLaw J G S τ g σ * obs t u v y σ = k / (∑ σ, w σ) * w' σ := fun σ => by
    have := pinWeight_obs (S := S) (τ := τ) (g := g) h0 ht huv h1 h2 y σ
    rw [← hw, ← hw', ← hk] at this
    rw [pinLaw, gibbs, ← hw, div_mul_eq_mul_div, mul_comm (w σ), this]
    ring
  simp_rw [e, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity)]
  simp only [smean, pinLaw, gibbs, ← hw']
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The exact identity for the mean discrepancy, as an algebraic fact. Here `z` is the discrepancy
before the observation, `zb` the total one after it, `c` the covariance with `X_u + signJ X_v`, `r` and `m`
the first two moments of `X_u + signJ X_v`, and `H`, `Hb` the sums of the discrepancies at `u` and `v`. -/
theorem identity_aux {α r m c z zb H Hb : ℝ} (h1 : 1 - α ^ 2 * r ^ 2 ≠ 0) (h2 : 1 - α ^ 2 * m ≠ 0)
    (e1 : zb = z - α ^ 2 * c * H / (1 - α ^ 2 * r ^ 2))
    (e2 : Hb = H - α ^ 2 * (m - r ^ 2) * H / (1 - α ^ 2 * r ^ 2)) :
    z = zb + α ^ 2 / (1 - α ^ 2 * m) * c * Hb := by
  have e3 : Hb = H * (1 - α ^ 2 * m) / (1 - α ^ 2 * r ^ 2) := by rw [e2]; field_simp; ring
  rw [e1, e3]; field_simp; ring

/-- The discrepancy after both outcomes. -/
theorem dev_obs_sum [Interaction] {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) {u v : V} (huv : G.Adj u v)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - signJ * lam t)
    (ξ : (V → Bool) → ℝ) (i : V) :
    ∑ y, dev (fun σ => obs t u v y σ * ξ σ) (pinLaw J' G S τ (obsField t u v g y)) i =
      dev ξ (pinLaw J G S τ g) i - (t / 2) ^ 2 *
        (scov (pinLaw J G S τ g) i u + signJ * scov (pinLaw J G S τ g) i v) *
        (dev ξ (pinLaw J G S τ g) u + signJ * dev ξ (pinLaw J G S τ g) v) /
        (1 - (t / 2) ^ 2 * (smean (pinLaw J G S τ g) u + signJ * smean (pinLaw J G S τ g) v) ^ 2) := by
  set π := pinLaw J G S τ g with hπ
  have hl : IsLaw π := pinLaw_isLaw
  set p := smean π i with hp
  set r := smean π u + signJ * smean π v with hr
  set c := scov π i u + signJ * scov π i v with hc
  set α := t / 2 with hα
  have hr2 : |r| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_signJ, one_mul]; linarith [abs_smean_le_one hl u, abs_smean_le_one hl v])
  have hαr : |α * r| < 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α)]
    nlinarith [abs_nonneg r]
  obtain ⟨b1, b2⟩ := abs_lt.1 hαr
  set n := ∑ σ, ξ σ with hn
  set x := ∑ σ, ξ σ * spin (σ i) with hx
  set s := ∑ σ, ξ σ * spin (σ u) + signJ * ∑ σ, ξ σ * spin (σ v) with hs
  have m1 : ∀ y : Bool, ∑ σ, π σ * obs t u v y σ = (1 + spin y * α * r) / 2 := fun y => by
    have : ∀ σ, π σ * obs t u v y σ =
        (π σ + spin y * α * (π σ * spin (σ u) + signJ * (π σ * spin (σ v)))) / 2 := fun σ => by
      unfold obs; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hl.sum_eq_one]
    rfl
  have m2 : ∀ y : Bool, ∑ σ, π σ * obs t u v y σ * spin (σ i) =
      (p + spin y * α * (c + p * r)) / 2 := fun y => by
    have : ∀ σ, π σ * obs t u v y σ * spin (σ i) =
        (π σ * spin (σ i) + spin y * α * (π σ * (spin (σ i) * spin (σ u)) +
          signJ * (π σ * (spin (σ i) * spin (σ v))))) / 2 := fun σ => by
      unfold obs; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hc, hp, hr, scov, smean]
    ring
  have m3 : ∀ y : Bool, smean (pinLaw J' G S τ (obsField t u v g y)) i =
      (p + spin y * α * (c + p * r)) / (1 + spin y * α * r) := fun y => by
    rw [smean_obs h0 ht huv h1 h2 y i, ← hπ, m1, m2, div_div_div_cancel_right₀ (by norm_num)]
  have m4 : ∀ (y : Bool) (a : ℝ), ∑ σ, obs t u v y σ * ξ σ * (spin (σ i) - a) =
      (x + spin y * α * ∑ σ, ξ σ * (spin (σ i) * (spin (σ u) + signJ * spin (σ v))) -
        a * (n + spin y * α * s)) / 2 := fun y a => by
    have : ∀ σ, obs t u v y σ * ξ σ * (spin (σ i) - a) =
        (ξ σ * spin (σ i) + spin y * α * (ξ σ * (spin (σ i) * (spin (σ u) + signJ * spin (σ v)))) -
          a * (ξ σ + spin y * α * (ξ σ * spin (σ u) + signJ * (ξ σ * spin (σ v))))) / 2 := fun σ => by
      unfold obs; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have m5 : ∀ j, dev ξ π j = ∑ σ, ξ σ * spin (σ j) - n * smean π j := fun j => by
    simp only [dev, mul_sub, Finset.sum_sub_distrib, hn, Finset.sum_mul]
  have d1 : 1 + α * r ≠ 0 := by linarith
  have d2 : 1 - α * r ≠ 0 := by linarith
  have d3 : 1 - α ^ 2 * r ^ 2 ≠ 0 := by
    rw [show 1 - α ^ 2 * r ^ 2 = (1 + α * r) * (1 - α * r) by ring]; exact mul_ne_zero d1 d2
  have m6 : dev ξ π u + signJ * dev ξ π v = s - n * r := by rw [m5, m5]; ring
  rw [m6, m5 i, ← hx, ← hp]
  simp only [dev, m3, Fintype.sum_bool]
  rw [m4, m4, show spin true = 1 from rfl, show spin false = -1 from rfl]
  rw [show 1 + 1 * α * r = 1 + α * r by ring, show 1 + -1 * α * r = 1 - α * r by ring,
    show 1 - α ^ 2 * r ^ 2 = (1 + α * r) * (1 - α * r) by ring]
  field_simp
  ring

/-- **One observation.** The discrepancy is controlled by those after the observation. -/
theorem dev_obs [Interaction] {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) {u v : V} (huv : G.Adj u v)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - signJ * lam t)
    (ξ : (V → Bool) → ℝ) (i : V) :
    |dev ξ (pinLaw J G S τ g) i| ≤
      ∑ y, (|dev (fun σ => obs t u v y σ * ξ σ) (pinLaw J' G S τ (obsField t u v g y)) i| +
        (t / 2) ^ 2 / (1 - t ^ 2) *
          (|scov (pinLaw J G S τ g) i u| + |scov (pinLaw J G S τ g) i v|) *
          (|dev (fun σ => obs t u v y σ * ξ σ) (pinLaw J' G S τ (obsField t u v g y)) u| +
            |dev (fun σ => obs t u v y σ * ξ σ) (pinLaw J' G S τ (obsField t u v g y)) v|)) := by
  set π := pinLaw J G S τ g with hπ
  have hl : IsLaw π := pinLaw_isLaw
  set Y : Bool → V → ℝ := fun y j =>
    dev (fun σ => obs t u v y σ * ξ σ) (pinLaw J' G S τ (obsField t u v g y)) j with hY
  set r := smean π u + signJ * smean π v with hr
  set c := scov π i u + signJ * scov π i v with hc
  have hc0 : |c| ≤ |scov π i u| + |scov π i v| := by
    rw [hc]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_signJ, one_mul]
  have key := fun j => dev_obs_sum (S := S) (τ := τ) (g := g) h0 ht huv h1 h2 ξ j
  rw [← hπ] at key
  have hr2 : |r| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_signJ, one_mul]; linarith [abs_smean_le_one hl u, abs_smean_le_one hl v])
  have hr4 : r ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  have ht2 : t ^ 2 < 1 := by nlinarith
  set m := (scov π u u + signJ * scov π u v) + signJ * (scov π v u + signJ * scov π v v) + r ^ 2 with hm
  have hm4 : m ≤ 4 := by
    have e : m = ∑ σ, π σ * (spin (σ u) + signJ * spin (σ v)) ^ 2 := by
      have : ∀ σ, π σ * (spin (σ u) + signJ * spin (σ v)) ^ 2 =
          (π σ * (spin (σ u) * spin (σ u)) + signJ * (π σ * (spin (σ u) * spin (σ v)))) +
            signJ * (π σ * (spin (σ v) * spin (σ u)) + signJ * (π σ * (spin (σ v) * spin (σ v)))) := fun σ => by ring
      simp_rw [this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [hm, hr, scov]; ring
    rw [e, ← one_mul (4 : ℝ), ← hl.sum_eq_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hl.nonneg σ)
    rcases signJ_cases with h | h <;> cases σ u <;> cases σ v <;> norm_num [spin, h]
  have d1 : 0 < 1 - (t / 2) ^ 2 * r ^ 2 := by nlinarith [sq_nonneg t]
  have d2 : 1 - t ^ 2 ≤ 1 - (t / 2) ^ 2 * m := by nlinarith [sq_nonneg t]
  have d3 : 0 < 1 - t ^ 2 := by linarith
  have id1 := identity_aux d1.ne' (d3.trans_le d2).ne' (key i) (Hb := ∑ y, Y y u + signJ * ∑ y, Y y v)
    (H := dev ξ π u + signJ * dev ξ π v) (by
      have e1 := key u
      have e2 := key v
      simp only [hY]
      rw [e1, e2, hm]
      ring)
  have hγ : (t / 2) ^ 2 / (1 - (t / 2) ^ 2 * m) ≤ (t / 2) ^ 2 / (1 - t ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) d3 d2
  have hγ0 : 0 ≤ (t / 2) ^ 2 / (1 - (t / 2) ^ 2 * m) :=
    div_nonneg (by positivity) (d3.trans_le d2).le
  rw [id1]
  refine (abs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul (mul_le_mul hγ hc0 (abs_nonneg _) (by positivity)) ?_
    (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_signJ, one_mul]
  exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)

end

end CriticalMixing.IsingUpper.Cost
