import CriticalMixing.Core.Chain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A slow observable forces a long mixing time

Let `a k = μ[f P^k f]` for a centered `f`. The chain is an average of orthogonal projections of
`L²(μ)`, so `a` is nonnegative and log-convex and hence `a k ≥ (1 - 1/R)^k a 0` when
`R * dirichlet w f ≤ variance μ f`. If the chain has mixed at time `k`, then `P^k` halves the
supremum norm of every centered function, so `a (k m) ≤ 2^{-m} M²` for all `m`. Comparing the two
as `m → ∞` gives `(1 - 1/R)^k ≤ 1/2` and `k ≥ R/2`. No eigenfunction is needed.
-/

noncomputable section

namespace CriticalMixing

open Finset Matrix Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bilinear form of `L²(μ)`. -/
def pair (w f g : (V → Bool) → ℝ) : ℝ := ∑ σ, gibbs w σ * (f σ * g σ)

theorem pair_comm (w f g : (V → Bool) → ℝ) : pair w f g = pair w g f :=
  Finset.sum_congr rfl fun σ _ => by ring

theorem cauchy_schwarz {ι : Type*} (s : Finset ι) {m : ι → ℝ} (hm : ∀ i ∈ s, 0 ≤ m i)
    (F G : ι → ℝ) :
    (∑ i ∈ s, m i * (F i * G i)) ^ 2 ≤
      (∑ i ∈ s, m i * (F i * F i)) * ∑ i ∈ s, m i * (G i * G i) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hm i hi) (mul_self_nonneg _))
    (fun i hi => mul_nonneg (hm i hi) (mul_self_nonneg _)) fun i _ => le_of_eq (by ring)

omit [Fintype V] in
theorem condExp_update (w f : (V → Bool) → ℝ) (v : V) (σ : V → Bool) (b : Bool) :
    condExp w v f (update σ v b) = condExp w v f σ := by
  simp [condExp]

/-- `condExp w v` is the orthogonal projection on functions that ignore `v`. -/
theorem pair_condExp {w : (V → Bool) → ℝ} (hw : IsWeight w) (v : V) (f h : (V → Bool) → ℝ)
    (hh : ∀ σ b, h (update σ v b) = h σ) : pair w h (condExp w v f) = pair w h f := by
  have e1 : ∀ σ, gibbs w σ * (h σ * condExp w v f σ) =
      ∑ b, gibbs w σ * h σ * (w (update σ v b) * f (update σ v b)) /
        ∑ b, w (update σ v b) := by
    intro σ
    rw [condExp, ← Finset.sum_div, ← Finset.mul_sum]; ring
  simp only [pair]
  simp_rw [e1]
  rw [sum_update_swap v (fun σ τ => gibbs w σ * h σ * (w τ * f τ) / ∑ b, w (update σ v b))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [update_idem, hh]
  by_cases h0 : w σ = 0
  · simp [h0, gibbs]
  · have hp := fiber_pos hw.nonneg v h0
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp only [gibbs]
    rw [← Finset.sum_div]
    field_simp

theorem pair_condExp_condExp {w : (V → Bool) → ℝ} (hw : IsWeight w) (v : V)
    (f g : (V → Bool) → ℝ) : pair w (condExp w v f) (condExp w v g) = pair w f (condExp w v g) := by
  rw [pair_comm, pair_condExp hw v f _ (condExp_update w g v), pair_comm]

/-- The quadratic form of the chain is a sum of squares. -/
theorem pair_glauber {w : (V → Bool) → ℝ} (hw : IsWeight w) (f g : (V → Bool) → ℝ) :
    pair w f (glauber w *ᵥ g) = ∑ p : V × (V → Bool),
      (gibbs w p.2 / Fintype.card V) * (condExp w p.1 f p.2 * condExp w p.1 g p.2) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ v, ∑ σ, (gibbs w σ / Fintype.card V) * (condExp w v f σ * condExp w v g σ) =
      ∑ σ, (gibbs w σ / Fintype.card V) * (f σ * condExp w v g σ) := by
    intro v
    have := pair_condExp_condExp hw v f g
    simp only [pair] at this
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this]
  simp only
  simp_rw [e]
  rw [Finset.sum_comm, pair]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [glauber_mulVec, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem pair_glauber_comm {w : (V → Bool) → ℝ} (hw : IsWeight w) (f g : (V → Bool) → ℝ) :
    pair w f (glauber w *ᵥ g) = pair w (glauber w *ᵥ f) g := by
  rw [pair_comm w (glauber w *ᵥ f), pair_glauber hw, pair_glauber hw]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The autocorrelation `μ[f P^k f]`. -/
def corr (w f : (V → Bool) → ℝ) (k : ℕ) : ℝ := pair w f ((glauber w ^ k) *ᵥ f)

theorem pow_succ_mulVec (w f : (V → Bool) → ℝ) (k : ℕ) :
    (glauber w ^ (k + 1)) *ᵥ f = glauber w *ᵥ ((glauber w ^ k) *ᵥ f) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

theorem pair_pow_pow {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) (i j : ℕ) :
    pair w ((glauber w ^ i) *ᵥ f) ((glauber w ^ j) *ᵥ f) = corr w f (i + j) := by
  induction i generalizing j with
  | zero => simp [corr]
  | succ i ih =>
    rw [pow_succ_mulVec, ← pair_glauber_comm hw, ← pow_succ_mulVec, ih]
    congr 1; omega

theorem corr_nonneg {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) (k : ℕ) :
    0 ≤ corr w f k := by
  have hμ := hw.gibbs_law.nonneg
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [two_mul, ← pair_pow_pow hw]
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (hμ σ) (mul_self_nonneg _)
  · rw [two_mul, add_assoc, ← pair_pow_pow hw, pow_succ_mulVec, pair_glauber hw]
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (hμ _) (Nat.cast_nonneg _)) (mul_self_nonneg _)

theorem corr_log_convex {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) (k : ℕ) :
    corr w f (k + 1) ^ 2 ≤ corr w f k * corr w f (k + 2) := by
  have hμ := hw.gibbs_law.nonneg
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e1 : 2 * j + 1 = j + (j + 1) := by omega
    have e2 : 2 * j = j + j := by omega
    have e3 : 2 * j + 2 = (j + 1) + (j + 1) := by omega
    rw [e1, e2, show j + j + 2 = (j + 1) + (j + 1) by omega, ← pair_pow_pow hw,
      ← pair_pow_pow hw, ← pair_pow_pow hw]
    exact cauchy_schwarz univ (fun σ _ => hμ σ) _ _
  · have e1 : 2 * j + 1 + 1 = j + (j + 1 + 1) := by omega
    have e2 : 2 * j + 1 = j + (j + 1) := by omega
    have e3 : 2 * j + 1 + 2 = (j + 1) + (j + 1 + 1) := by omega
    rw [e1, e3, e2, ← pair_pow_pow hw, ← pair_pow_pow hw, ← pair_pow_pow hw,
      pow_succ_mulVec w f (j + 1), pow_succ_mulVec w f j, pair_glauber hw, pair_glauber hw,
      pair_glauber hw]
    exact cauchy_schwarz univ (fun p _ => div_nonneg (hμ _) (Nat.cast_nonneg _)) _ _

theorem corr_lower {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : θ * corr w f 0 ≤ corr w f 1) (k : ℕ) : θ ^ k * corr w f 0 ≤ corr w f k := by
  have step : ∀ k, θ * corr w f k ≤ corr w f (k + 1) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have hk := corr_nonneg hw f k
      have h1 := corr_nonneg hw f (k + 1)
      have hc := corr_log_convex hw f k
      rcases hk.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hc
        have : corr w f (k + 1) = 0 := by nlinarith
        rw [this, mul_zero]
        exact corr_nonneg hw f _
      · refine le_of_mul_le_mul_left ?_ h0
        nlinarith [mul_le_mul_of_nonneg_right ih h1]
  induction k with
  | zero => simp
  | succ k ih =>
    calc θ ^ (k + 1) * corr w f 0 = θ * (θ ^ k * corr w f 0) := by ring
      _ ≤ θ * corr w f k := mul_le_mul_of_nonneg_left ih hθ
      _ ≤ _ := step k

/-- The Dirichlet form is `μ[f²] - μ[f P f]`. -/
theorem dirichlet_eq [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) :
    dirichlet w f = corr w f 0 - corr w f 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ v, ∑ σ, gibbs w σ * (f σ - condExp w v f σ) ^ 2 =
      pair w f f - pair w f (condExp w v f) := by
    intro v
    have h1 := pair_condExp_condExp hw v f f
    have h2 : ∑ σ, gibbs w σ * (f σ - condExp w v f σ) ^ 2 = pair w f f -
        2 * pair w f (condExp w v f) + pair w (condExp w v f) (condExp w v f) := by
      simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [h2, h1]; ring
  have e1 : corr w f 1 = (∑ v, pair w f (condExp w v f)) / Fintype.card V := by
    simp only [corr, pow_one, pair, glauber_mulVec]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [dirichlet, e1]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, sub_div]
  simp [corr, hn]

theorem dirichlet_sub_const {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) (c : ℝ) :
    dirichlet w (fun σ => f σ - c) = dirichlet w f := by
  simp only [dirichlet]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : w σ = 0
  · simp [gibbs, h0]
  · have hp := fiber_pos hw.nonneg v h0
    congr 2
    simp only [condExp, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sub_div, mul_div_cancel_left₀ _ hp.ne']
    ring

theorem mean_glauber [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ) :
    mean (gibbs w) (glauber w *ᵥ f) = mean (gibbs w) f := by
  have h1 : ∀ σ, w σ ≠ 0 → (glauber w *ᵥ fun _ => (1 : ℝ)) σ = 1 := by
    intro σ h0
    rw [glauber_mulVec]
    have : ∀ v, condExp w v (fun _ => (1 : ℝ)) σ = 1 := by
      intro v
      simp only [condExp, mul_one]
      exact div_self (fiber_pos hw.nonneg v h0).ne'
    simp [this]
  have h2 := pair_glauber_comm hw (fun _ => (1 : ℝ)) f
  simp only [pair, one_mul] at h2
  rw [mean, h2, mean]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : w σ = 0
  · simp [gibbs, h0]
  · rw [h1 σ h0, one_mul]

/-- Testing the difference of two laws against a bounded function. -/
theorem abs_sum_sub_mul_le {Ω : Type*} [Fintype Ω] (p q g : Ω → ℝ) {M : ℝ}
    (hg : ∀ x, p x - q x = 0 ∨ |g x| ≤ M) : |∑ x, (p x - q x) * g x| ≤ 2 * tv p q * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : 2 * tv p q * M = ∑ x, |p x - q x| * M := by rw [tv, ← Finset.sum_mul]; ring
  rw [this]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  rcases hg x with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Once the chain has mixed, `P^k` halves the supremum of a centered function. -/
theorem halve [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) {k : ℕ}
    (hk : ∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4) {g : (V → Bool) → ℝ}
    (hg : mean (gibbs w) g = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ σ, w σ ≠ 0 → |g σ| ≤ M)
    (σ : V → Bool) (h0 : w σ ≠ 0) : |((glauber w ^ k) *ᵥ g) σ| ≤ M / 2 := by
  have e : ((glauber w ^ k) *ᵥ g) σ = ∑ τ, ((glauber w ^ k) σ τ - gibbs w τ) * g τ := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    rw [mean] at hg
    rw [hg, sub_zero]; rfl
  rw [e]
  refine (abs_sum_sub_mul_le ((glauber w ^ k) σ) (gibbs w) g (M := M) fun τ => ?_).trans ?_
  · by_cases h1 : w τ = 0
    · left; rw [(suppLaw_row hw h0 k).supp τ h1, hw.gibbs_law.supp τ h1, sub_zero]
    · right; exact hb τ h1
  · have := hk σ (lt_of_le_of_ne (hw.nonneg σ) (Ne.symm h0))
    nlinarith

theorem mean_pow [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) (f : (V → Bool) → ℝ)
    (k : ℕ) : mean (gibbs w) ((glauber w ^ k) *ᵥ f) = mean (gibbs w) f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ_mulVec, mean_glauber hw, ih]

theorem halve_iter [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w) {k : ℕ}
    (hk : ∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4) {g : (V → Bool) → ℝ}
    (hg : mean (gibbs w) g = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ σ, |g σ| ≤ M) (m : ℕ) :
    ∀ σ, w σ ≠ 0 → |((glauber w ^ (k * m)) *ᵥ g) σ| ≤ M / 2 ^ m := by
  induction m with
  | zero => intro σ _; simpa using hb σ
  | succ m ih =>
    intro σ h0
    have e : (glauber w ^ (k * (m + 1))) *ᵥ g = (glauber w ^ k) *ᵥ ((glauber w ^ (k * m)) *ᵥ g) := by
      rw [Matrix.mulVec_mulVec, ← pow_add]; congr 2; ring
    rw [e, pow_succ, ← div_div]
    exact halve hw hk (by rw [mean_pow hw, hg]) (by positivity) ih σ h0

/-- **Lower bound from a slow observable.** If `R * dirichlet w f ≤ variance μ f` for an `f` with
positive Dirichlet form, then the mixing time is at least `R / 2`. -/
theorem le_tmix_of_slow [Nonempty V] {w : (V → Bool) → ℝ} (hw : IsWeight w)
    {f : (V → Bool) → ℝ} {R : ℝ} (hf : 0 < dirichlet w f)
    (hR : R * dirichlet w f ≤ variance (gibbs w) f) : ENNReal.ofReal (R / 2) ≤ tmix w := by
  refine le_tmix fun k hk => ?_
  set g : (V → Bool) → ℝ := fun σ => f σ - mean (gibbs w) f with hg
  have hg0 : mean (gibbs w) g = 0 := by
    simp only [mean, hg, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hw.gibbs_law.sum_eq_one]; simp
  have hvar : variance (gibbs w) f = corr w g 0 := by
    simp only [variance, corr, pair, hg, pow_zero, Matrix.one_mulVec]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hdir : dirichlet w f = corr w g 0 - corr w g 1 := by
    rw [← dirichlet_eq hw, hg, dirichlet_sub_const hw]
  have h1 := corr_nonneg hw g 1
  have ha : 0 < corr w g 0 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ σ, |g σ| ≤ M :=
    ⟨∑ σ, |g σ|, fun σ => Finset.single_le_sum (f := fun σ => |g σ|)
      (fun _ _ => abs_nonneg _) (mem_univ σ)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hup : ∀ m, corr w g (k * m) ≤ M * (M / 2 ^ m) := by
    intro m
    have hi := halve_iter hw hk hg0 hM0 hM m
    calc corr w g (k * m) ≤ ∑ σ, gibbs w σ * (M * (M / 2 ^ m)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          by_cases h0 : w σ = 0
          · simp [gibbs, h0]
          · refine mul_le_mul_of_nonneg_left ?_ (hw.gibbs_law.nonneg σ)
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul (hM σ) (hi σ h0) (abs_nonneg _) hM0
      _ = _ := by rw [← Finset.sum_mul, hw.gibbs_law.sum_eq_one, one_mul]
  -- the contraction factor at the mixing time is at most one half
  have hθ : ∀ θ : ℝ, 0 ≤ θ → θ * corr w g 0 ≤ corr w g 1 → θ ^ k ≤ 1 / 2 := by
    intro θ h0 h
    by_contra hc
    push Not at hc
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M * M / corr w g 0) (by linarith : 1 < 2 * θ ^ k)
    rw [div_lt_iff₀ ha, mul_pow, ← pow_mul] at hm
    have h2 := (corr_lower hw g h0 h (k * m)).trans (hup m)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at h2
    linarith
  have hk0 : 1 ≤ (k : ℝ) := by
    have : k ≠ 0 := by
      rintro rfl
      have := hθ 0 le_rfl (by simpa using h1)
      norm_num at this
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  rcases le_total R 1 with hR1 | hR1
  · linarith
  · have hR0 : 0 < R := by linarith
    have h3 : (1 - 1 / R) * corr w g 0 ≤ corr w g 1 := by
      rw [hdir, hvar] at hR
      have : corr w g 0 - corr w g 1 ≤ corr w g 0 / R := by rwa [le_div_iff₀' hR0]
      have e : (1 - 1 / R) * corr w g 0 = corr w g 0 - corr w g 0 / R := by ring
      linarith
    have h4 : 1 / R ≤ 1 := by rwa [div_le_one hR0]
    have h5 := hθ _ (by linarith) h3
    have h6 := one_add_mul_le_pow (a := -(1 / R)) (by linarith) k
    rw [← sub_eq_add_neg] at h6
    have h7 : 1 / 2 ≤ k * (1 / R) := by linarith
    rw [mul_one_div, le_div_iff₀ hR0] at h7
    linarith

end CriticalMixing
