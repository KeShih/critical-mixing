import CriticalMixing.Ising.Dense.Biclique
import CriticalMixing.Ising.Lower.Antiferromagnetic

/-! # Sharp lower bounds for every admissible size and degree -/

noncomputable section
open Finset
open scoped Classical ENNReal

namespace CriticalMixing
open IsingUpper

namespace IsingDense

theorem dense_lower {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) (hu : n < 2 * Δ) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
      (∃ c : Fin n → Bool, ∀ i j, G.Adj i j → c i ≠ c j) ∧
      ENNReal.ofReal (1 / 8192 * antiRate n Δ) ≤ tmix (isingPoly (antiC Δ) G) := by
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq
    (show Δ ≤ (univ : Finset (Fin n)).card by simpa using hn.le)
  let B := Aᶜ
  have hB : B.card = n - Δ := by rw [show B = Aᶜ from rfl, card_compl, Fintype.card_fin, hA]
  have hc : ∀ i j, (biclique A).Adj i j → part A i ≠ part A j := fun _ _ h => h
  refine ⟨biclique A, biclique_degree hA hn hu, ⟨part A, hc⟩, ?_⟩
  rw [Ising.tmix_anti hΔ, Ising.tmix_bipartite _ hc]
  let w := (Δ : ℝ)⁻¹ * B.card
  have hd : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hs : (Δ : ℝ)⁻¹ * A.card = 1 := by rw [hA, inv_mul_cancel₀ hd.ne']
  have hle : B.card ≤ Δ := by omega
  have hw1 : w ≤ 1 := by
    unfold w
    rw [inv_mul_le_iff₀ hd, mul_one]
    exact_mod_cast hle
  have hwg : 1 - 2 * gap n Δ ≤ w := by
    have h : 1 - (n : ℝ) / (2 * Δ) ≤ gap n Δ := le_max_right _ _
    have he : 1 - 2 * (1 - (n : ℝ) / (2 * Δ)) = w := by
      unfold w
      rw [hB, Nat.cast_sub hn.le]
      field_simp
      ring
    linarith
  have hX := other_block hΔ hn hu hA.le hle (G := biclique A) (fun _ hi => biclique_left hi) hs
  have hY := other_block hΔ hn hu hle hA.le (G := biclique A)
    (fun _ hi => biclique_right (mem_compl.mp hi)) (w := w) rfl
  refine blocks_slow hΔ hn (isingWeight_pos _ _) (IsingLower.isingWeight_flip _ _)
    (by unfold w; positivity) hw1 hwg hX hY (mag_flip _ _) ?_ (mag_start _ _)
  exact (mag_start _ _).trans hs

end IsingDense

/-- An exact-degree bipartite witness throughout the crossover. -/
theorem antiOptimalLower {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
      (∃ c : Fin n → Bool, ∀ i j, G.Adj i j → c i ≠ c j) ∧
      ENNReal.ofReal (1 / 8192 * antiRate n Δ) ≤ tmix (isingPoly (antiC Δ) G) := by
  rcases lt_or_ge n (2 * Δ) with hu | hu
  · exact IsingDense.dense_lower hΔ hn hu
  obtain ⟨G, hG, hc, h⟩ := antiLower hΔ hu
  refine ⟨G, hG, hc, (ENNReal.ofReal_le_ofReal ?_).trans h⟩
  rw [IsingDense.rate_small hΔ hu]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end CriticalMixing
