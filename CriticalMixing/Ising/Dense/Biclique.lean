import CriticalMixing.Ising.Dense.Block
import CriticalMixing.Ising.Lower.Observable
import CriticalMixing.Ising.Polynomial

/-! # Complete bipartite graphs with prescribed maximum degree -/

noncomputable section
open Finset Function
open scoped Classical ENNReal

namespace CriticalMixing.IsingDense
open IsingUpper

variable {n Δ : ℕ}

def part (A : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ A)

def biclique (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := part A i ≠ part A j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma biclique_left {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (j : Fin n) :
    (biclique A).Adj i j ↔ j ∈ Aᶜ := by simp [biclique, part, hi]

lemma biclique_right {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) (j : Fin n) :
    (biclique A).Adj i j ↔ j ∈ A := by simp [biclique, part, hi]

lemma biclique_degree {A : Finset (Fin n)} (hA : A.card = Δ) (hn : Δ < n) (hu : n < 2 * Δ) :
    (biclique A).maxDegree = Δ := by
  have hb : (Aᶜ : Finset (Fin n)).card = n - Δ := by rw [card_compl, Fintype.card_fin, hA]
  have hright (i : Fin n) (hi : i ∉ A) : (biclique A).degree i = Δ := by
    have he : (biclique A).neighborFinset i = A := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, biclique_right hi]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, hA]
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun i => ?_) ?_
  · by_cases hi : i ∈ A
    · have he : (biclique A).neighborFinset i = Aᶜ := by
        ext j
        rw [SimpleGraph.mem_neighborFinset, biclique_left hi]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, he, hb]
      omega
    · exact (hright i hi).le
  · obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (Aᶜ : Finset (Fin n)).card by omega)
    exact (hright i (mem_compl.mp hi)).symm.le.trans ((biclique A).degree_le_maxDegree i)

lemma conditional_tanh {W : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 < W x)
    (x : Fin n → Bool) (i : Fin n) {a C : ℝ}
    (h : ∀ b : Bool, W (update x i b) = C * Real.exp (spin b * a)) :
    conditional W x i = Real.tanh a := by
  rw [conditional, condExp, div_eq_iff (fiber_pos (fun y => (hw y).le) i (hw x).ne').ne']
  simp only [Fintype.sum_bool, h, update_self, show spin true = 1 from rfl,
    show spin false = -1 from rfl, one_mul, neg_one_mul]
  linear_combination C * tanh_pair a

lemma conditional_field (b : ℝ) (G : SimpleGraph (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    conditional (isingWeight b G) x i =
      Real.tanh (field b G 0 i (fun j => spin (x j))) := by
  obtain ⟨C, hc⟩ := weight_pair b G ∅ (fun _ => true) 0 (i := i) (by simp) x
  apply conditional_tanh (isingWeight_pos b G) x i (C := C)
  intro t
  simpa [isingWeight_eq, pinWeight, Agree] using hc t

lemma other_field (b : ℝ) {G : SimpleGraph (Fin n)} {i : Fin n} {B : Finset (Fin n)}
    (hi : ∀ j, G.Adj i j ↔ j ∈ B) (x : Fin n → Bool) :
    conditional (isingWeight b G) x i = Real.tanh (mag B b x) := by
  rw [conditional_field, field, Pi.zero_apply, zero_add, mag, Finset.mul_sum]
  congr 1
  refine (sum_subset (subset_univ B) (f := fun j => toward (fun _ => b) G i j * spin (x j))
    (fun j _ hj => by simp [toward, hi, hj])).symm.trans ?_
  exact sum_congr rfl fun j hj => by simp [toward, hi, hj]

lemma other_block (hΔ : 3 ≤ Δ) (hn : Δ < n) (hu : n < 2 * Δ)
    {A B : Finset (Fin n)} {G : SimpleGraph (Fin n)} (hA : A.card ≤ Δ) (hB : B.card ≤ Δ)
    (he : ∀ i ∈ A, ∀ j, G.Adj i j ↔ j ∈ B)
    {w : ℝ} (hw : (Δ : ℝ)⁻¹ * A.card = w) :
    Block (glauber (isingWeight (betaC Δ) G)) (n : ℝ)⁻¹ w (mag A (Δ : ℝ)⁻¹) (mag B (Δ : ℝ)⁻¹) := by
  have h0 : 0 < n := by omega
  have hd : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hn0 : (0 : ℝ) < n := by positivity
  have hc {S : Finset (Fin n)} (hs : S.card ≤ Δ) : (Δ : ℝ)⁻¹ * S.card ≤ 1 := by
    rw [inv_mul_le_iff₀ hd, mul_one]
    exact_mod_cast hs
  have hl : (Δ : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd hn0, one_mul]
    exact_mod_cast hu.le
  refine mag_block h0 (isingWeight_pos _ G) (by positivity) hl hw
    (hw.symm.le.trans (hc hA)) _ fun x i hi => ?_
  rw [other_field _ (he i hi)]
  refine (Influence.tanh_lip _ _).trans ?_
  have h : mag B (betaC Δ) x - mag B (Δ : ℝ)⁻¹ x =
      (betaC Δ * Δ - 1) * mag B (Δ : ℝ)⁻¹ x := by
    unfold mag
    field_simp
  rw [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr (beta_bounds hΔ).1)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (beta_bounds hΔ).1)
    (mag_le (by positivity) (hc hB) x)).trans ?_
  rw [← div_eq_mul_inv]
  exact (dense_beta hΔ h0 hu).2

end CriticalMixing.IsingDense
