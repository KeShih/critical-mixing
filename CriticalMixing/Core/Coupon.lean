import CriticalMixing.Core.HardCoreReduction
import CriticalMixing.Core.Survive

/-!
# The coupon-collector lower bound

The graph is a star with `Δ` leaves and isolated vertices, and the chain starts with every vertex
except the center occupied. If `k < n log n / 8`, then about `n^{3/4}` vertices have never been
updated and remain occupied, while the mean number of occupied vertices under the Gibbs measure is
at most `n λ ≤ 24 n/Δ ≤ 24 log² n`. The bounded values of `n` only need a nonzero mixing time.
-/

noncomputable section

open scoped ENNReal

namespace CriticalMixing

open Finset Matrix Function

/-- The star with center `0` and leaves `1, …, Δ`; the other vertices are isolated. -/
def star (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ 0 < v.val ∧ v.val ≤ Δ) ∨ (v.val = 0 ∧ 0 < u.val ∧ u.val ≤ Δ)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

open scoped Classical in
theorem star_maxDegree {n Δ : ℕ} (hΔ : 1 ≤ Δ) (hn : Δ < n) : (star n Δ).maxDegree = Δ := by
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => ?_) ?_
  · by_cases hu : u.val = 0
    · have : (star n Δ).neighborFinset u ⊆
          (Finset.Icc 1 Δ).attachFin (fun m hm => by rw [Finset.mem_Icc] at hm; omega) := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rw [Finset.mem_attachFin, Finset.mem_Icc]
        rcases hv with h | h <;> omega
      have h := Finset.card_le_card this
      rw [Finset.card_attachFin, Nat.card_Icc] at h
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega
    · have : (star n Δ).neighborFinset u ⊆ {⟨0, by omega⟩} := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        rw [Finset.mem_singleton]
        ext
        rcases hv with h | h
        · exact absurd h.1 hu
        · exact h.1
      have h := Finset.card_le_card this
      rw [Finset.card_singleton] at h
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega
  · refine le_trans ?_ ((star n Δ).degree_le_maxDegree ⟨0, by omega⟩)
    have : (Finset.Icc 1 Δ).attachFin (fun m hm => by rw [Finset.mem_Icc] at hm; omega) ⊆
        (star n Δ).neighborFinset ⟨0, by omega⟩ := by
      intro v hv
      rw [Finset.mem_attachFin, Finset.mem_Icc] at hv
      rw [SimpleGraph.mem_neighborFinset]
      exact Or.inl ⟨rfl, by omega, hv.2⟩
    have h := Finset.card_le_card this
    rw [Finset.card_attachFin, Nat.card_Icc] at h
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega

/-- The start: every vertex except the center is occupied. -/
def leaves (n : ℕ) : Fin n → Bool := fun v => decide (v.val ≠ 0)

theorem leaves_feasible {lam : ℝ} (hl : 0 < lam) (n Δ : ℕ) :
    0 < hardCoreWeight lam (star n Δ) (leaves n) := by
  rw [hardCoreWeight, ite_eq_left]
  · positivity
  · rintro u v h ⟨h1, h2⟩
    simp only [leaves, decide_eq_true_eq] at h1 h2
    rcases h with h | h
    · exact h1 h.1
    · exact h2 h.1

theorem card_occ_leaves {n : ℕ} (hn : 0 < n) : (occ (leaves n)).card = n - 1 := by
  have : occ (leaves n) = univ.erase ⟨0, hn⟩ := by
    ext v
    simp [occ, leaves, Fin.ext_iff]
  rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The test function `1{σ v = true}`. -/
def ind {V : Type*} (v : V) (σ : V → Bool) : ℝ := if σ v = true then 1 else 0

/-- Removing `v` from an independent set: `w σ ≤ λ w (σ - v)` when `v` is occupied. -/
theorem hardCoreWeight_true_le {V : Type*} [Fintype V] [DecidableEq V] {lam : ℝ} (hl : 0 < lam)
    (G : SimpleGraph V) (v : V) (σ : V → Bool) :
    hardCoreWeight lam G (update σ v true) ≤ lam * hardCoreWeight lam G (update σ v false) := by
  have hw := isWeight_hardCore hl G
  by_cases h : ∀ a b, G.Adj a b → ¬(update σ v true a = true ∧ update σ v true b = true)
  · have h' : ∀ a b, G.Adj a b → ¬(update σ v false a = true ∧ update σ v false b = true) := by
      rintro a b hab ⟨h1, h2⟩
      refine h a b hab ⟨?_, ?_⟩
      · by_cases ha : a = v
        · subst ha; simp
        · rw [update_of_ne ha] at h1 ⊢
          exact h1
      · by_cases hb : b = v
        · subst hb; simp
        · rw [update_of_ne hb] at h2 ⊢
          exact h2
    rw [hardCoreWeight, hardCoreWeight, ite_eq_left h, ite_eq_left h', ← pow_succ']
    refine le_of_eq ?_
    congr 1
    have e : (univ.filter fun u => update σ v true u = true) =
        insert v (univ.filter fun u => update σ v false u = true) := by
      ext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    rw [e, Finset.card_insert_of_notMem (by simp)]
  · rw [hardCoreWeight, ite_eq_right h]
    exact mul_nonneg hl.le (hw.nonneg _)

theorem gibbs_ind_le {V : Type*} [Fintype V] [DecidableEq V] {lam : ℝ} (hl : 0 < lam)
    (G : SimpleGraph V) (v : V) : ∑ σ, gibbs (hardCoreWeight lam G) σ * ind v σ ≤ lam := by
  have hw := isWeight_hardCore hl G
  set w := hardCoreWeight lam G with hwdef
  -- average over the value at `v`
  have havg : ∀ F : (V → Bool) → ℝ, ∑ σ, ∑ b, F (update σ v b) = 2 * ∑ σ, F σ := by
    intro F
    rw [sum_update_swap v (fun _ τ => F τ)]
    simp [Finset.mul_sum, two_mul]
  have h1 : ∑ σ, w σ * ind v σ ≤ lam * ∑ σ, w σ := by
    have h2 : ∑ σ, ∑ b, w (update σ v b) * ind v (update σ v b) ≤
        ∑ σ, ∑ b, lam * w (update σ v b) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [ind, update_self, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero,
        add_zero]
      have := hardCoreWeight_true_le hl G v σ
      have := mul_nonneg hl.le (hw.nonneg (update σ v true))
      linarith
    rw [havg (fun σ => w σ * ind v σ), havg (fun σ => lam * w σ), ← Finset.mul_sum] at h2
    linarith
  simp only [gibbs]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_le_iff₀ hw.pos]
  exact h1

/-- Markov's inequality for the number of occupied vertices under the Gibbs measure. -/
theorem gibbs_many_le {V : Type*} [Fintype V] [DecidableEq V] {lam : ℝ} (hl : 0 < lam)
    (G : SimpleGraph V) {T : ℝ} (hT : 0 < T) :
    ∑ σ, gibbs (hardCoreWeight lam G) σ * many T σ ≤ Fintype.card V * lam / T := by
  have hw := isWeight_hardCore hl G
  rw [le_div_iff₀ hT, Finset.sum_mul]
  have h1 : ∀ σ : V → Bool, many T σ * T ≤ ∑ v, ind v σ := by
    intro σ
    have e : ∑ v, ind v σ = (occ σ).card := by
      simp [ind, occ]
    rw [e, many]
    split_ifs with h
    · simpa using h
    · simp
  calc ∑ σ, gibbs (hardCoreWeight lam G) σ * many T σ * T
      ≤ ∑ σ, ∑ v, gibbs (hardCoreWeight lam G) σ * ind v σ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [mul_assoc, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h1 σ) (hw.gibbs_law.nonneg σ)
    _ = ∑ v, ∑ σ, gibbs (hardCoreWeight lam G) σ * ind v σ := Finset.sum_comm
    _ ≤ ∑ _v : V, lam := Finset.sum_le_sum fun v _ => gibbs_ind_le hl G v
    _ = _ := by simp

/-- Testing two laws against a function with values in `[0,1]`. -/
theorem sum_sub_le_tv {Ω : Type*} [Fintype Ω] {p q g : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    ∑ x, p x * g x - ∑ x, q x * g x ≤ tv p q := by
  have e : ∑ x, p x * g x - ∑ x, q x * g x = ∑ x, (p x - q x) * (g x - 1 / 2) := by
    have : ∀ x, (p x - q x) * (g x - 1 / 2) =
        p x * g x - q x * g x - (p x / 2 - q x / 2) := fun x => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, hp.sum_eq_one, hq.sum_eq_one]
    ring
  rw [e, tv, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
  rw [abs_mul, div_eq_mul_one_div |p x - q x|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [h0 x, h1 x]

/-- A model with two feasible configurations has nonzero mixing time. -/
theorem ne_zero_of_mixed {V : Type*} [Fintype V] [DecidableEq V] {w : (V → Bool) → ℝ}
    (hw : IsWeight w) {σ τ : V → Bool} (hσ : 0 < w σ) (hτ : 0 < w τ) (hne : σ ≠ τ) {k : ℕ}
    (hk : ∀ σ, 0 < w σ → tv ((glauber w ^ k) σ) (gibbs w) ≤ 1 / 4) : k ≠ 0 := by
  rintro rfl
  have h : ∀ ρ, 0 < w ρ → 3 / 4 ≤ gibbs w ρ := by
    intro ρ hρ
    have h1 := hk ρ hρ
    rw [row_zero] at h1
    have h2 := sum_sub_le_tv (g := Pi.single ρ 1) (suppLaw_single hρ.ne').toIsLaw
      hw.gibbs_law.toIsLaw (fun x => by rw [Pi.single_apply]; split_ifs <;> norm_num)
      (fun x => by rw [Pi.single_apply]; split_ifs <;> norm_num)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
      ite_true] at h2 h1
    linarith
  have h3 : gibbs w σ + gibbs w τ ≤ 1 := by
    rw [← hw.gibbs_law.sum_eq_one, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ => hw.gibbs_law.nonneg x
  linarith [h σ hσ, h τ hτ]

/-- What mixing at time `k` implies for the number of untouched vertices. -/
theorem untouched_le {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) {k : ℕ}
    (hk : ∀ σ, 0 < hardCoreWeight (lambdaC Δ) (star n Δ) σ →
      tv ((glauber (hardCoreWeight (lambdaC Δ) (star n Δ)) ^ k) σ)
        (gibbs (hardCoreWeight (lambdaC Δ) (star n Δ))) ≤ 1 / 4) :
    (1 - 1 / (n : ℝ)) ^ k * ((n : ℝ) - 1) ≤ 16 / 3 + 64 * (n / Δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hl := lambdaC_pos hΔ
  have hw := isWeight_hardCore hl (star n Δ)
  have hf := leaves_feasible hl n Δ
  have hn1 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hq : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hcard : ((occ (leaves n)).card : ℝ) = n - 1 := by
    rw [card_occ_leaves (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  set T := (1 - 1 / (n : ℝ)) ^ k * ((n : ℝ) - 1) / 2 with hT
  have hT0 : 0 < T := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  have h1 := survive_half (T := T) (by rw [Fintype.card_fin]; omega) (occ (leaves n)) k
    (by rw [hcard, Fintype.card_fin]) hT0
  have h2 := survive_le hw T k (leaves n) hf.ne'
  have h3 := gibbs_many_le hl (star n Δ) hT0
  have h4 := sum_sub_le_tv (g := many T) (suppLaw_row hw hf.ne' k).toIsLaw hw.gibbs_law.toIsLaw
    (fun x => by unfold many; split_ifs <;> norm_num)
    (fun x => by unfold many; split_ifs <;> norm_num)
  have h5 := hk (leaves n) hf
  have e : ((glauber (hardCoreWeight (lambdaC Δ) (star n Δ)) ^ k) *ᵥ many T) (leaves n) =
      ∑ σ, (glauber (hardCoreWeight (lambdaC Δ) (star n Δ)) ^ k) (leaves n) σ * many T σ := rfl
  rw [e] at h2
  rw [Fintype.card_fin] at h3
  have h6 : (n : ℝ) * lambdaC Δ ≤ 24 * (n / Δ) := by
    have : lambdaC Δ ≤ 24 / Δ := by
      refine (lambdaC_upper hΔ).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    calc (n : ℝ) * lambdaC Δ ≤ n * (24 / Δ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have h7 : 3 / 4 ≤ 2 / T + 24 * (n / Δ) / T := by
    have := div_le_div_of_nonneg_right h6 hT0.le
    linarith
  rw [← add_div, le_div_iff₀ hT0] at h7
  have e2 : (1 - 1 / (n : ℝ)) ^ k * ((n : ℝ) - 1) = 2 * T := by rw [hT]; ring
  rw [e2]
  linarith

/-- With fewer than `n log n / 8` steps and `n ≥ 10^8`, too many vertices are untouched. -/
theorem many_untouched {n k : ℕ} (hn : 10 ^ 8 ≤ n) (hk : (k : ℝ) < n * Real.log n / 8) :
    16 / 3 + 64 * Real.log n ^ 2 < (1 - 1 / (n : ℝ)) ^ k * ((n : ℝ) - 1) := by
  have hn8 : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < 10 ^ 8 by norm_num]
  set r := √(√(√(n : ℝ))) with hr
  have hr8 : r ^ 8 = n := by
    have e1 := Real.sq_sqrt hn0.le
    have e2 := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
    have e3 := Real.sq_sqrt (Real.sqrt_nonneg (√(n : ℝ)))
    have e4 : r ^ 8 = ((r ^ 2) ^ 2) ^ 2 := by ring
    rw [e4, hr, e3, e2, e1]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr10 : 10 ≤ r := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hr0 (by norm_num : 8 ≠ 0)
    rw [hr8] at this; linarith
  have hlog : Real.log n = 8 * Real.log r := by rw [← hr8, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  -- each factor is at least `exp (-2/n)`
  have hq : Real.exp (-(2 / (n : ℝ))) ≤ 1 - 1 / (n : ℝ) := by
    have hy0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have hy : 1 / (n : ℝ) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith [show (2 : ℝ) ≤ 10 ^ 8 by norm_num]
    have h1 := Real.add_one_le_exp (2 / (n : ℝ))
    have e : 2 / (n : ℝ) = 2 * (1 / n) := by ring
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h1
    rw [inv_le_iff_one_le_mul₀ (by linarith), e]
    nlinarith
  have hqk : (r ^ 2)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hq k)
    rw [← Real.exp_natCast_mul, ← Real.exp_log (by positivity : 0 < (r ^ 2)⁻¹), Real.log_inv,
      Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h1 : (k : ℝ) * (2 / n) ≤ 2 * Real.log r := by
      rw [mul_div_assoc', div_le_iff₀ hn0]
      rw [hlog] at hk
      linarith
    push_cast
    linarith
  have hn2 : (n : ℝ) / 2 ≤ n - 1 := by linarith [show (2 : ℝ) ≤ 10 ^ 8 by norm_num]
  have h1 : r ^ 6 / 2 ≤ (1 - 1 / (n : ℝ)) ^ k * ((n : ℝ) - 1) := by
    calc r ^ 6 / 2 = (r ^ 2)⁻¹ * (n / 2) := by rw [← hr8]; field_simp
      _ ≤ _ := mul_le_mul hqk hn2 (by positivity) (le_trans (by positivity) hqk)
  refine lt_of_lt_of_le ?_ h1
  have h2 : Real.log n ^ 2 ≤ 64 * r ^ 2 := by
    rw [hlog, mul_pow]
    have := pow_le_pow_left₀ hlr0 hlr 2
    linarith
  have h3 : (10 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr10 4
  have h4 : (10 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr10 2
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg r)]

/-- **The coupon-collector lower bound.** -/
theorem hardCoreCoupon : HardCoreCoupon := by
  refine ⟨1 / 10 ^ 16, by positivity, fun n Δ hΔ hn h => ⟨star n Δ, star_maxDegree (by omega) hn,
    le_tmix fun k hk => ?_⟩⟩
  have hl := lambdaC_pos hΔ
  have hw := isWeight_hardCore hl (star n Δ)
  have hlog := one_le_log (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  rcases lt_or_ge n (10 ^ 8) with hsmall | hlarge
  · have hempty : 0 < hardCoreWeight (lambdaC Δ) (star n Δ) (fun _ => false) := by
      simp [hardCoreWeight]
    have hne : leaves n ≠ fun _ => false := by
      intro he
      have := congrFun he ⟨1, by omega⟩
      simp [leaves] at this
    have h1 : (1 : ℝ) ≤ k := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2
        (ne_zero_of_mixed hw (leaves_feasible hl n Δ) hempty hne hk)
    have h2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
    have h3 : (n : ℝ) ≤ 10 ^ 8 := by exact_mod_cast hsmall.le
    have h4 : (n : ℝ) * Real.log n ≤ 10 ^ 8 * 10 ^ 8 :=
      mul_le_mul h3 (h2.trans h3) (by linarith) (by norm_num)
    linarith
  · by_contra hc
    push Not at hc
    have h1 : (k : ℝ) < n * Real.log n / 8 := by
      have : 0 < (n : ℝ) * Real.log n := by positivity
      linarith
    have h2 := untouched_le hΔ hn hk
    have h3 := many_untouched hlarge h1
    have h4 : (n : ℝ) / Δ ≤ Real.log n ^ 2 := by rw [div_le_iff₀ hΔ0]; linarith
    linarith

end CriticalMixing
