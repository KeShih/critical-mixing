import CriticalMixing.HardCore.Upper.Entropy.Site

/-!
# Comparison of the means of two laws by one-site rules

This replaces the stationary coupling in the proof of Lemma 5.3. An *estimate* for two laws `ξ`, `π` is
a vector `e` with `|E_ξ f - E_π f| ≤ ∑ δ_j e_j` whenever a change at `j` changes `f` by at most `δ_j`.
If `π` is invariant under resampling `i` by the rule `c`, and the rule depends on `j` by at most `T_j`,
then `e_i` may be replaced by `l_i + ∑ T_j e_j`, where `l_i` is the mean distance between `c` and the
conditional probability under `ξ` (`est_step`). Hence every supersolution of `l + T e ≤ e` is an
estimate (`est_of_super`). No coupling and no limit of laws is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A change at `j` changes `f` by at most `δ j`. -/
def Lip (f : (V → Bool) → ℝ) (δ : V → ℝ) : Prop :=
  ∀ σ j, |f (update σ j true) - f (update σ j false)| ≤ δ j

/-- The vector `e` bounds the difference of all means. -/
def Est (ξ π : (V → Bool) → ℝ) (e : V → ℝ) : Prop :=
  ∀ f δ, Lip f δ → |mean ξ f - mean π f| ≤ ∑ j, δ j * e j

/-- Resampling `i`: occupied with probability `c σ`. -/
def heat (i : V) (c f : (V → Bool) → ℝ) : (V → Bool) → ℝ := fun σ =>
  c σ * f (update σ i true) + (1 - c σ) * f (update σ i false)

/-- A rule for the site `i` whose dependence on the site `j` is at most `T j`. -/
structure IsRule (i : V) (c : (V → Bool) → ℝ) (T : V → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ c σ
  le_one : ∀ σ, c σ ≤ 1
  insens : ∀ σ b, c (update σ i b) = c σ
  lip : ∀ σ j, j ≠ i → |c (update σ j true) - c (update σ j false)| ≤ T j

/-- The rule `c` gives the conditional occupation probabilities of `w` at `i`. -/
def Cond (w : (V → Bool) → ℝ) (i : V) (c : (V → Bool) → ℝ) : Prop :=
  ∀ σ, w (update σ i true) = c σ * (w (update σ i true) + w (update σ i false))

/-- The mean distance between `c` and the conditional probability under `ξ`. -/
def locDist (ξ : (V → Bool) → ℝ) (i : V) (c : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, |ξ (update σ i true) - c σ * (ξ (update σ i true) + ξ (update σ i false))|) / 2

theorem Lip.nonneg {f : (V → Bool) → ℝ} {δ : V → ℝ} (h : Lip f δ) (j : V) : 0 ≤ δ j :=
  (abs_nonneg _).trans (h (fun _ => false) j)

theorem Lip.heat {i : V} {c f : (V → Bool) → ℝ} {T δ : V → ℝ} (hc : IsRule i c T) (h : Lip f δ) :
    Lip (heat i c f) fun j => if j = i then 0 else δ j + T j * δ i := by
  intro σ j
  by_cases hj : j = i
  · subst hj
    simp [HardCoreUpper.heat, hc.insens]
  simp only [HardCoreUpper.heat, ite_eq_right hj]
  have e1 := h (update σ i true) j
  have e2 := h (update σ i false) j
  have e3 := h (update σ j false) i
  have e4 := hc.lip σ j hj
  have c0 := hc.nonneg (update σ j true)
  have c1 := hc.le_one (update σ j true)
  simp only [update_comm hj] at e1 e2 e3 ⊢
  set A1 := f (update (update σ i true) j true)
  set A0 := f (update (update σ i true) j false)
  set B1 := f (update (update σ i false) j true)
  set B0 := f (update (update σ i false) j false)
  set u := c (update σ j true)
  set v := c (update σ j false)
  have e : u * A1 + (1 - u) * B1 - (v * A0 + (1 - v) * B0) =
      u * (A1 - A0) + (1 - u) * (B1 - B0) + (u - v) * (A0 - B0) := by ring
  rw [e]
  have h1 : |u * (A1 - A0)| ≤ u * δ j := by rw [abs_mul, abs_of_nonneg c0]; gcongr
  have h2 : |(1 - u) * (B1 - B0)| ≤ (1 - u) * δ j := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    exact mul_le_mul_of_nonneg_left e2 (by linarith)
  have h3 : |(u - v) * (A0 - B0)| ≤ T j * δ i := by
    rw [abs_mul]
    exact mul_le_mul e4 e3 (abs_nonneg _) ((abs_nonneg _).trans e4)
  calc _ ≤ |u * (A1 - A0)| + |(1 - u) * (B1 - B0)| + |(u - v) * (A0 - B0)| := abs_add_three _ _ _
    _ ≤ u * δ j + (1 - u) * δ j + T j * δ i := by linarith
    _ = _ := by ring

/-- One step of the recursion for the estimates. -/
theorem est_step {ξ π : (V → Bool) → ℝ} {i : V} {c : (V → Bool) → ℝ} {T e e' : V → ℝ} {l : ℝ}
    (hc : IsRule i c T) (hT : ∀ j, 0 ≤ T j)
    (hπ : ∀ f, mean π (heat i c f) = mean π f)
    (hξ : ∀ f δ, Lip f δ → |mean ξ f - mean ξ (heat i c f)| ≤ δ i * l)
    (he : Est ξ π e) (he0 : ∀ j, 0 ≤ e j) (h1 : ∀ j, j ≠ i → e j ≤ e' j)
    (h2 : l + ∑ j, T j * e j ≤ e' i) : Est ξ π e' := by
  intro f δ hf
  have a1 := hξ f δ hf
  have a2 := he _ _ (hf.heat hc)
  rw [hπ f] at a2
  have hδ := hf.nonneg
  have a3 : ∑ j, (if j = i then 0 else δ j + T j * δ i) * e j ≤
      ∑ j, (if j = i then 0 else δ j * e' j) + δ i * ∑ j, T j * e j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · simp only [ite_eq_left hj, zero_mul, zero_add]
      exact mul_nonneg (hδ i) (mul_nonneg (hT j) (he0 j))
    · simp only [ite_eq_right hj]
      nlinarith [mul_le_mul_of_nonneg_left (h1 j hj) (hδ j)]
  have a4 : ∑ j, δ j * e' j = ∑ j, (if j = i then 0 else δ j * e' j) + δ i * e' i := by
    rw [← Finset.add_sum_erase univ _ (mem_univ i),
      ← Finset.add_sum_erase univ (fun j => if j = i then 0 else δ j * e' j) (mem_univ i)]
    simp only [ite_true, zero_add]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have a5 : |mean ξ f - mean π f| ≤
      |mean ξ f - mean ξ (heat i c f)| + |mean ξ (heat i c f) - mean π f| := abs_sub_le _ _ _
  have a6 := mul_le_mul_of_nonneg_left h2 (hδ i)
  rw [a4]; linarith

theorem Lip.sub_le {f : (V → Bool) → ℝ} {δ : V → ℝ} (h : Lip f δ) (σ τ : V → Bool) :
    f σ - f τ ≤ ∑ j, δ j := by
  have one : ∀ (ρ : V → Bool) j b, f (update ρ j b) - f ρ ≤ δ j := by
    intro ρ j b
    have h1 := abs_le.1 (h ρ j)
    have h0 := h.nonneg j
    have e : f ρ = f (update ρ j (ρ j)) := by rw [update_eq_self]
    rw [e]
    cases b <;> cases ρ j <;> simp <;> linarith [h1.1, h1.2]
  have key : ∀ s : Finset V, f (s.piecewise σ τ) - f τ ≤ ∑ j ∈ s, δ j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hj]
      linarith [one (s.piecewise σ τ) j (σ j)]
  simpa using key univ

theorem est_one {ξ π : (V → Bool) → ℝ} (hξ : IsLaw ξ) (hπ : IsLaw π) {e : V → ℝ}
    (he : ∀ j, 1 ≤ e j) : Est ξ π e := by
  intro f δ hf
  have h1 : ∀ {p q : (V → Bool) → ℝ}, IsLaw p → IsLaw q → mean p f - mean q f ≤ ∑ j, δ j := by
    intro p q hp hq
    have h2 : ∀ τ, mean p f - ∑ j, δ j ≤ f τ := by
      intro τ
      have := Shared.mean_mono hp (f := f) (g := fun _ => f τ + ∑ j, δ j)
        fun σ => by linarith [hf.sub_le σ τ]
      rw [Shared.mean_const hp] at this
      linarith
    have := Shared.mean_mono hq (g := f) h2
    rw [Shared.mean_const hq] at this
    linarith
  have h3 : ∑ j, δ j ≤ ∑ j, δ j * e j :=
    Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (hf.nonneg j) (he j)
  rw [abs_le]
  constructor
  · linarith [h1 hπ hξ]
  · linarith [h1 hξ hπ]

/-- Every supersolution is an estimate. -/
theorem est_of_super {ξ π : (V → Bool) → ℝ} (hξ : IsLaw ξ) (hπ : IsLaw π)
    {c : V → (V → Bool) → ℝ} {T : V → V → ℝ} {l e : V → ℝ}
    (hc : ∀ i, IsRule i (c i) (T i)) (hT : ∀ i j, 0 ≤ T i j) (hrow : ∀ i, ∑ j, T i j ≤ 1 / 2)
    (hinv : ∀ i f, mean π (heat i (c i) f) = mean π f)
    (hl : ∀ i f δ, Lip f δ → |mean ξ f - mean ξ (heat i (c i) f)| ≤ δ i * l i)
    (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, l i + ∑ j, T i j * e j ≤ e i) : Est ξ π e := by
  have sweep : ∀ θ : ℝ, 0 ≤ θ → Est ξ π (fun j => e j + θ) → Est ξ π fun j => e j + θ / 2 := by
    intro θ hθ h
    have key : ∀ s : Finset V, Est ξ π fun j => e j + if j ∈ s then θ / 2 else θ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h
      | insert i s hi ih =>
        refine est_step (hc i) (hT i) (hinv i) (hl i) ih (fun j => ?_) (fun j hj => ?_) ?_
        · have := he0 j
          split_ifs <;> linarith
        · simp [hj]
        · have h1 : ∑ j, T i j * (e j + if j ∈ s then θ / 2 else θ) ≤
              ∑ j, T i j * e j + θ * ∑ j, T i j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have := hT i j
            split_ifs
            · nlinarith [mul_nonneg this hθ]
            · linarith
          have h2 := mul_le_mul_of_nonneg_left (hrow i) hθ
          simp only [Finset.mem_insert, true_or, ite_true]
          linarith [he i]
    simpa using key univ
  have hk : ∀ k : ℕ, Est ξ π fun j => e j + (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => exact est_one hξ hπ fun j => by simpa using he0 j
    | succ k ih =>
      have := sweep _ (by positivity) ih
      simpa [pow_succ, div_eq_mul_inv] using this
  intro f δ hf
  have hlim : Filter.Tendsto (fun k : ℕ => ∑ j, δ j * (e j + (1 / 2 : ℝ) ^ k)) Filter.atTop
      (nhds (∑ j, δ j * (e j + 0))) :=
    tendsto_finsetSum _ fun j _ => ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_add (e j)).const_mul (δ j)
  simpa using ge_of_tendsto' hlim fun k => hk k f δ hf

theorem Est.occ {ξ π : (V → Bool) → ℝ} {e : V → ℝ} (h : Est ξ π e) (i : V) :
    |occ ξ i - occ π i| ≤ e i := by
  have := h (fun σ => Shared.occ σ i) (fun j => if j = i then 1 else 0) fun σ j => by
    by_cases hj : j = i
    · subst hj; simp [Shared.occ]
    · simp [Shared.occ, hj, Ne.symm hj]
  simpa [HardCoreUpper.occ, Shared.marg] using this

/-! ## Rules from conditional probabilities -/

theorem mean_heat {p c f : (V → Bool) → ℝ} {i : V} (hi : ∀ σ b, c (update σ i b) = c σ) :
    2 * mean p (heat i c f) = ∑ σ, (p (update σ i true) + p (update σ i false)) *
      (c σ * f (update σ i true) + (1 - c σ) * f (update σ i false)) := by
  rw [mean, ← sum_pair i]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [heat, hi, update_idem]; ring

/-- A law is invariant under its own conditional probabilities. -/
theorem Cond.mean_heat {p c : (V → Bool) → ℝ} {i : V} (h : Cond p i c)
    (hi : ∀ σ b, c (update σ i b) = c σ) (f : (V → Bool) → ℝ) :
    mean p (heat i c f) = mean p f := by
  have h1 := HardCoreUpper.mean_heat (p := p) (f := f) hi
  have h2 : 2 * mean p f = ∑ σ, (p (update σ i true) * f (update σ i true) +
      p (update σ i false) * f (update σ i false)) := by rw [mean, ← sum_pair i]
  have h3 : 2 * mean p (heat i c f) = 2 * mean p f := by
    rw [h1, h2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := h σ
    linear_combination (f (update σ i false) - f (update σ i true)) * this
  linarith

theorem mean_sub_heat_le {ξ c f : (V → Bool) → ℝ} {i : V} {δ : V → ℝ}
    (hi : ∀ σ b, c (update σ i b) = c σ) (hf : Lip f δ) :
    |mean ξ f - mean ξ (heat i c f)| ≤ δ i * locDist ξ i c := by
  have h1 := HardCoreUpper.mean_heat (p := ξ) (f := f) hi
  have h2 : 2 * mean ξ f = ∑ σ, (ξ (update σ i true) * f (update σ i true) +
      ξ (update σ i false) * f (update σ i false)) := by rw [mean, ← sum_pair i]
  have h3 : 2 * (mean ξ f - mean ξ (heat i c f)) =
      ∑ σ, (ξ (update σ i true) - c σ * (ξ (update σ i true) + ξ (update σ i false))) *
        (f (update σ i true) - f (update σ i false)) := by
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h4 : |2 * (mean ξ f - mean ξ (heat i c f))| ≤ δ i * (2 * locDist ξ i c) := by
    rw [h3, locDist, mul_div_cancel₀ _ two_ne_zero, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf σ i) (abs_nonneg _)
  rw [abs_mul, abs_two] at h4
  linarith

/-- The occupation probability is the mean of the conditional probability. -/
theorem Cond.occ_eq {p c : (V → Bool) → ℝ} {i : V} (h : Cond p i c)
    (hi : ∀ σ b, c (update σ i b) = c σ) : occ p i = mean p c := by
  have := h.mean_heat hi fun σ => Shared.occ σ i
  rw [occ, Shared.marg, ← this]
  exact congrArg _ (funext fun σ => by simp [heat, Shared.occ])

end CriticalMixing.HardCoreUpper
