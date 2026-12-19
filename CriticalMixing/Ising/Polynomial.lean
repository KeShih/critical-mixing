import CriticalMixing.Ising.Gauge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Ising model in the edge activity parameter

The weight is one monomial in the activity. Each monochromatic edge contributes
a factor of `B`. The two critical activities are reciprocals.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing

variable {V : Type*} [Fintype V]

/-- Number of monochromatic edges. -/
def monoEdges (G : SimpleGraph V) (x : V → Bool) : ℕ :=
  #{e ∈ G.edgeFinset | x e.out.1 = x e.out.2}

/-- The zero-field Ising weight in polynomial form. -/
def isingPoly (B : ℝ) (G : SimpleGraph V) (x : V → Bool) : ℝ :=
  B ^ monoEdges G x

def ferroC (Δ : ℕ) : ℝ := (Δ : ℝ) / (Δ - 2)

def antiC (Δ : ℕ) : ℝ := ((Δ : ℝ) - 2) / Δ

/-- Ferromagnetic critical mixing, with one factor `Δ / (Δ - 2)` per monochromatic edge. -/
def FerromagneticIsingMixing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ENNReal.ofReal (c * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ worstMix n Δ (isingPoly (ferroC Δ)) ∧
    worstMix n Δ (isingPoly (ferroC Δ)) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (3 / 2 : ℝ))

/-- The dense correction is one up to the critical window around half the order. -/
def antiScale (n Δ : ℕ) : ℝ :=
  max 1 (√(n : ℝ) * (1 - (n : ℝ) / (2 * Δ)))

def antiRate (n Δ : ℕ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (antiScale n Δ)) / antiScale n Δ

/-- Antiferromagnetic critical mixing, with a matching lower bound for every size and degree. -/
def AntiferromagneticIsingMixing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ENNReal.ofReal (c * antiRate n Δ) ≤ worstMix n Δ (isingPoly (antiC Δ)) ∧
    worstMix n Δ (isingPoly (antiC Δ)) ≤ ENNReal.ofReal (C * antiRate n Δ)

namespace Ising

omit [Fintype V] in
lemma edge_energy (x : V → Bool) (e : Sym2 V) :
    Sym2.lift ⟨fun u v => spin (x u) * spin (x v), fun _ _ => mul_comm _ _⟩ e =
      2 * (if x e.out.1 = x e.out.2 then (1 : ℝ) else 0) - 1 := by
  have h : s(e.out.1, e.out.2) = e := by rw [Sym2.mk, e.out_eq]
  conv => lhs; rw [← h, Sym2.lift_mk]
  dsimp
  cases hu : x e.out.1 <;> cases hv : x e.out.2 <;> norm_num [spin]

theorem poly_eq (β : ℝ) (G : SimpleGraph V) (x : V → Bool) :
    isingPoly (Real.exp (2 * β)) G x =
      Real.exp (β * G.edgeFinset.card) * isingWeight β G x := by
  unfold isingPoly isingWeight
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  simp_rw [edge_energy]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const]
  simp only [monoEdges, nsmul_eq_mul, mul_one]
  ring

lemma ferro_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) : ferroC Δ = Real.exp (2 * betaC Δ) := by
  have hp : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hp' : (0 : ℝ) < (Δ : ℝ) - 2 := by linarith
  rw [betaC, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by positivity)]
  rfl

lemma anti_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) : antiC Δ = Real.exp (2 * -betaC Δ) := by
  rw [mul_neg, Real.exp_neg, ← ferro_eq hΔ, ferroC, inv_div, antiC]

variable [DecidableEq V]

theorem tmix_poly (β : ℝ) (G : SimpleGraph V) :
    tmix (isingPoly (Real.exp (2 * β)) G) = tmix (isingWeight β G) := by
  apply tmix_flip (c := fun _ => false) (Real.exp_pos (β * G.edgeFinset.card))
  intro x
  have h : flip (fun _ : V => false) x = x := by funext v; rfl
  rw [h, poly_eq]

theorem tmix_ferro {Δ : ℕ} (hΔ : 3 ≤ Δ) (G : SimpleGraph V) :
    tmix (isingPoly (ferroC Δ) G) = tmix (isingWeight (betaC Δ) G) := by
  rw [ferro_eq hΔ, tmix_poly]

theorem tmix_anti {Δ : ℕ} (hΔ : 3 ≤ Δ) (G : SimpleGraph V) :
    tmix (isingPoly (antiC Δ) G) = tmix (isingWeight (-betaC Δ) G) := by
  rw [anti_eq hΔ, tmix_poly]

omit [DecidableEq V] in
lemma weight_bipartite (β : ℝ) {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (x : V → Bool) :
    isingWeight (-β) G (flip c x) = isingWeight β G x := by
  unfold isingWeight
  rw [neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun e he => ?_
  induction e with
  | _ u v =>
    have h := hc u v (by simpa using he)
    simp only [Sym2.lift_mk]
    cases hu : c u <;> cases hv : c v <;> simp [hu, hv] at h
    all_goals cases hx : x u <;> cases hy : x v <;> norm_num [flip, flipBit, hu, hv, hx, hy, spin]

/-- A two-colouring conjugates the two heat-bath chains. -/
theorem tmix_bipartite (β : ℝ) {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    tmix (isingWeight (-β) G) = tmix (isingWeight β G) := by
  apply tmix_flip (c := c) (a := 1) (by norm_num)
  intro x
  rw [weight_bipartite β hc, one_mul]

end Ising

end CriticalMixing
