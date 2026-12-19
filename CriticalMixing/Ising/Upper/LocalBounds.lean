import CriticalMixing.Ising.Upper.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases

/-!
# Local bounds at the critical temperature

`Δ · β_c(Δ) ≤ (log 27) / 2`, every free spin of a pinned critical Ising law without field has variance
at least `1 / 8`, and every relative entropy with respect to the critical Ising law is at most `3n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper

theorem betaC_nonneg {Δ : ℕ} (h : 3 ≤ Δ) : 0 ≤ betaC Δ := by
  have h' : (3 : ℝ) ≤ Δ := by exact_mod_cast h
  refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
  rw [le_div_iff₀ (by linarith)]; linarith

theorem deg_mul_betaC_le {Δ : ℕ} (h : 3 ≤ Δ) : 2 * (Δ * betaC Δ) ≤ Real.log 27 := by
  have e : 2 * (Δ * betaC Δ) = Real.log (((Δ : ℝ) / (Δ - 2)) ^ Δ) := by
    rw [Real.log_pow, betaC]; ring
  rcases Nat.lt_or_ge Δ 6 with h6 | h6
  · rw [e]
    interval_cases Δ <;> exact Real.log_le_log (by norm_num) (by norm_num)
  · have h' : (6 : ℝ) ≤ Δ := by exact_mod_cast h6
    have h1 : Real.log ((Δ : ℝ) / (Δ - 2)) ≤ 2 / (Δ - 2) := by
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans (le_of_eq ?_)
      have : (Δ : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    have h2 : (Δ : ℝ) * (2 / (Δ - 2)) ≤ 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith
    have h3 : (3 : ℝ) ≤ Real.log 27 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 2.7182818286 ^ 3 := by gcongr
        _ ≤ 27 := by norm_num
    rw [betaC]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Δ)]

section Energy

variable {V : Type} [Fintype V]

theorem abs_bond (σ : V → Bool) (e : Sym2 V) : |bond σ e| = 1 := by
  induction e with
  | _ u v => simp [bond, abs_mul, abs_spin]

open scoped Classical in
theorem abs_energy_le (G : SimpleGraph V) {Δ : ℕ} (hG : G.maxDegree ≤ Δ) (b : ℝ)
    (σ : V → Bool) : |energy (fun _ => b) G σ| ≤ |b| * (Fintype.card V * Δ / 2) := by
  have h1 : |energy (fun _ => b) G σ| ≤ |b| * G.edgeFinset.card := by
    unfold energy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul, abs_bond, mul_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : 2 * G.edgeFinset.card ≤ Fintype.card V * Δ := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine (Finset.sum_le_card_nsmul _ _ Δ fun v _ => (G.degree_le_maxDegree v).trans hG).trans ?_
    simp
  have h3 : (2 : ℝ) * G.edgeFinset.card ≤ Fintype.card V * Δ := by exact_mod_cast h2
  refine h1.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b))

open scoped Classical in
/-- Flipping one spin changes the energy by at most `2 |b| Δ`. -/
theorem energy_flip_le (G : SimpleGraph V) {Δ : ℕ} (hG : G.maxDegree ≤ Δ) (b : ℝ)
    {σ σ' : V → Bool} {i : V} (h : ∀ v, v ≠ i → σ' v = σ v) :
    energy (fun _ => b) G σ ≤ energy (fun _ => b) G σ' + 2 * (Δ * |b|) := by
  have h1 : ∀ e ∈ G.edgeFinset, b * bond σ e - b * bond σ' e ≤
      if e ∈ G.incidenceFinset i then 2 * |b| else 0 := by
    intro e he
    split_ifs with hi
    · have a1 := le_abs_self (b * bond σ e)
      have a2 := neg_le_abs (b * bond σ' e)
      rw [abs_mul, abs_bond, mul_one] at a1 a2
      linarith
    · have : bond σ e = bond σ' e := by
        induction e with
        | _ u v =>
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff] at hi
          have hadj : G.Adj u v := by simpa using he
          have hu : u ≠ i := fun hu => hi ⟨hadj, Or.inl hu.symm⟩
          have hv : v ≠ i := fun hv => hi ⟨hadj, Or.inr hv.symm⟩
          simp [bond, h u hu, h v hv]
      rw [this, sub_self]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ((G.edgeFinset.filter (· ∈ G.incidenceFinset i)).card : ℝ) ≤ Δ := by
    have : (G.edgeFinset.filter (· ∈ G.incidenceFinset i)).card ≤ G.degree i := by
      rw [← G.card_incidenceFinset_eq_degree i]
      exact Finset.card_le_card fun e he => (Finset.mem_filter.1 he).2
    exact_mod_cast this.trans ((G.degree_le_maxDegree i).trans hG)
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * |b|)
  unfold energy
  linarith

end Energy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Flip the spin at `i`. -/
def flip (i : V) (σ : V → Bool) : V → Bool := Function.update σ i (!σ i)

theorem flip_self (i : V) (σ : V → Bool) : flip i σ i = !σ i := by simp [flip]

theorem flip_ne {i v : V} (h : v ≠ i) (σ : V → Bool) : flip i σ v = σ v := by simp [flip, h]

theorem flip_flip (i : V) : Function.Involutive (flip i) := fun σ => by
  funext v
  by_cases h : v = i
  · subst h; simp [flip_self]
  · simp [flip_ne h]

open scoped Classical in
theorem critLaw_flip_le [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : SimpleGraph V} (hG : G.maxDegree ≤ Δ)
    {S : Finset V} {i : V} (hi : i ∉ S) (τ σ : V → Bool) :
    critLaw Δ G S τ 0 σ ≤ 27 * critLaw Δ G S τ 0 (flip i σ) := by
  have hZ : (0 : ℝ) < ∑ σ, pinWeight (fun _ => signedBeta Δ) G S τ 0 σ := sum_pinWeight_pos
  suffices pinWeight (fun _ => signedBeta Δ) G S τ 0 σ ≤
      27 * pinWeight (fun _ => signedBeta Δ) G S τ 0 (flip i σ) by
    unfold critLaw pinLaw gibbs
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right this hZ.le
  by_cases h : Agree S σ τ
  · have h' : Agree S (flip i σ) τ := fun v hv => by
      rw [flip_ne (by rintro rfl; exact hi hv), h v hv]
    unfold pinWeight
    rw [ite_eq_left h, ite_eq_left h']
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 := energy_flip_le G hG (signedBeta Δ) (σ := σ) (σ' := flip i σ)
      fun v hv => flip_ne hv σ
    rw [abs_signedBeta, abs_of_nonneg (betaC_nonneg hΔ)] at h1
    calc Real.exp (energy (fun _ => signedBeta Δ) G σ)
        ≤ Real.exp (Real.log 27 + energy (fun _ => signedBeta Δ) G (flip i σ)) :=
          Real.exp_le_exp.2 (by linarith [deg_mul_betaC_le hΔ])
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  · have := pinWeight_nonneg (J := fun _ => signedBeta Δ) (G := G) (S := S) (τ := τ) (a := 0) (flip i σ)
    conv_lhs => unfold pinWeight
    rw [ite_eq_right h]; linarith

open scoped Classical in
theorem abs_smean_critLaw_le [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : SimpleGraph V} (hG : G.maxDegree ≤ Δ)
    {S : Finset V} {i : V} (hi : i ∉ S) (τ : V → Bool) :
    |smean (critLaw Δ G S τ 0) i| ≤ 13 / 14 := by
  set p := critLaw Δ G S τ 0 with hp
  have hl : IsLaw p := critLaw_isLaw
  have key : ∀ c : ℝ, |c| ≤ 1 → 1 + c * smean p i ≤ 27 * (1 - c * smean p i) := by
    intro c hc
    have hexp : ∀ c : ℝ, ∑ σ, p σ * (1 + c * spin (σ i)) = 1 + c * smean p i := fun c => by
      simp_rw [mul_add, mul_one]
      rw [Finset.sum_add_distrib, hl.sum_eq_one, smean, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun σ _ => by ring
    have hpos : ∀ σ : V → Bool, 0 ≤ 1 + c * spin (σ i) := fun σ => by
      have : |c * spin (σ i)| ≤ 1 := by rw [abs_mul, abs_spin, mul_one]; exact hc
      linarith [(abs_le.1 this).1]
    calc 1 + c * smean p i = ∑ σ, p σ * (1 + c * spin (σ i)) := (hexp c).symm
      _ ≤ ∑ σ, 27 * (p (flip i σ) * (1 + -c * spin (flip i σ i))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [flip_self, spin_not, neg_mul_neg, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (critLaw_flip_le hΔ hG hi τ σ) (hpos σ)
      _ = 27 * ∑ σ, p σ * (1 + -c * spin (σ i)) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp (flip_flip i).toPerm fun σ => p σ * (1 + -c * spin (σ i))
      _ = 27 * (1 - c * smean p i) := by rw [hexp]; ring
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith

open scoped Classical in
/-- Every free spin has variance at least `1 / 8` when there is no field. -/
theorem svar_critLaw_ge [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : SimpleGraph V} (hG : G.maxDegree ≤ Δ)
    {S : Finset V} {i : V} (hi : i ∉ S) (τ : V → Bool) :
    1 / 8 ≤ 1 - smean (critLaw Δ G S τ 0) i ^ 2 := by
  have h := abs_le.1 (abs_smean_critLaw_le hΔ hG hi τ)
  nlinarith

open scoped Classical in
/-- The relative entropy with respect to the critical Ising law is at most linear. -/
theorem kl_ising_le [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) {G : SimpleGraph V} (hG : G.maxDegree ≤ Δ)
    {ν : (V → Bool) → ℝ} (hν : IsLaw ν) :
    kl ν (gibbs (isingWeight (signedBeta Δ) G)) ≤ 3 * Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have hb := betaC_nonneg hΔ
  have hE := abs_energy_le G hG (signedBeta Δ)
  rw [abs_signedBeta, abs_of_nonneg hb] at hE
  have hlog27 : Real.log 27 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (27 : ℝ) ≤ 2.7182818283 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : betaC Δ * (n * Δ / 2) ≤ n := by
    have := mul_le_mul_of_nonneg_left ((deg_mul_betaC_le hΔ).trans hlog27) hn0
    nlinarith
  have hZ : ∑ σ : V → Bool, isingWeight (signedBeta Δ) G σ ≤ Real.exp (2 * n) := by
    calc ∑ σ : V → Bool, isingWeight (signedBeta Δ) G σ ≤ ∑ _σ : V → Bool, Real.exp n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [isingWeight_eq]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans ((hE σ).trans hB))
      _ = Real.exp (Real.log 2 * n) * Real.exp n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Real.exp_mul, Real.exp_log (by norm_num), hn, Real.rpow_natCast]
          simp
      _ ≤ Real.exp n * Real.exp n := by gcongr; nlinarith
      _ = Real.exp (2 * n) := by rw [← Real.exp_add]; ring_nf
  have hμ : ∀ σ, -(3 * n) ≤ Real.log (gibbs (isingWeight (signedBeta Δ) G) σ) := by
    intro σ
    have hZ0 : 0 < ∑ σ : V → Bool, isingWeight (signedBeta Δ) G σ :=
      Finset.sum_pos (fun σ _ => isingWeight_pos _ G σ) univ_nonempty
    rw [gibbs, Real.log_div (isingWeight_pos _ G σ).ne' hZ0.ne', isingWeight_eq, Real.log_exp]
    have h1 := (Real.log_le_log hZ0 hZ).trans_eq (Real.log_exp _)
    have h2 := (abs_le.1 ((hE σ).trans hB)).1
    linarith
  unfold kl
  calc ∑ σ, ν σ * Real.log (ν σ / gibbs (isingWeight (signedBeta Δ) G) σ)
      ≤ ∑ σ, ν σ * (3 * n) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases (hν.nonneg σ).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        rw [Real.log_div h0.ne' (gibbs_ising_pos _ G σ).ne']
        have h1 : ν σ ≤ 1 := by
          rw [← hν.sum_eq_one]
          exact Finset.single_le_sum (fun σ _ => hν.nonneg σ) (mem_univ σ)
        linarith [hμ σ, Real.log_nonpos h0.le h1]
    _ = 3 * n := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

end CriticalMixing.IsingUpper
