import CriticalMixing.Core.Interfaces
import CriticalMixing.Ising.Lower.Annealed
import CriticalMixing.Ising.Lower.Observable

/-!
# A slow observable for the critical Ising model

`isingSlow` proves the interface `IsingSlow` with constant `1 / 688`. The graph is a suitable lift of `K_{Δ+1}` with
`⌊n / (Δ + 1)⌋` sheets together with isolated vertices, and the observable is the sum of the spins on the lift.
-/

noncomputable section

open Finset

namespace CriticalMixing

namespace IsingLower

/-- At criticality, `tanh β = 1 / (Δ - 1)`. -/
lemma tanh_betaC {Δ : ℕ} (hΔ : 3 ≤ Δ) : Real.tanh (betaC Δ) = 1 / ((Δ : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h2 : (0 : ℝ) < (Δ : ℝ) - 2 := by linarith
  have hpos : (0 : ℝ) < (Δ : ℝ) / (Δ - 2) := by positivity
  have hsq : Real.exp (betaC Δ) ^ 2 = (Δ : ℝ) / (Δ - 2) := by
    rw [← Real.exp_nat_mul, betaC]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hpos]
  have ha := Real.exp_pos (betaC Δ)
  have hsq' : Real.exp (betaC Δ) ^ 2 * (Δ - 2) = Δ := by rw [hsq]; field_simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have h1 : (Δ : ℝ) - 1 ≠ 0 := by linarith
  generalize Real.exp (betaC Δ) = a at *
  have h4 : a ^ 2 + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) h1]
  field_simp
  linear_combination hsq'

lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

end IsingLower

open IsingLower

/-- **A slow observable for the critical Ising model** at every degree and size. -/
theorem isingSlow : IsingSlow := by
  classical
  refine ⟨1 / 688, by norm_num, fun n Δ hΔ hn => ?_⟩
  -- the parameters
  obtain ⟨s, hs⟩ : ∃ s, s = Δ + 1 := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = n / s := ⟨_, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hs0 : 0 < s := by omega
  have hN : 0 < N := by rw [hNdef]; exact Nat.div_pos (by omega) hs0
  have hsN : s * N ≤ n := by rw [hNdef]; exact Nat.mul_div_le n s
  have hsN' : n < s * N + s := by
    rw [hNdef]; have := Nat.lt_mul_div_succ n hs0; rwa [Nat.mul_add, mul_one] at this
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.sqrt (N * d) := ⟨_, rfl⟩
  have hL1 : L * L ≤ N * d := by rw [hLdef]; exact Nat.sqrt_le _
  have hL2 : N * d < (L + 1) * (L + 1) := by rw [hLdef]; exact Nat.lt_succ_sqrt _
  have hNd : 0 < N * d := Nat.mul_pos hN (by omega)
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; omega
    · exact h
  have hL : 2 * L ≤ s * N := by
    by_contra h
    push Not at h
    have h1 : (s * N) * (s * N) < (2 * L) * (2 * L) := Nat.mul_lt_mul'' h h
    have h2 : 4 * d ≤ s * s := by rw [hs]; nlinarith [sq_nonneg ((d : ℤ) - 2)]
    have h3 : 4 * (N * d) ≤ (s * N) * (s * N) := by
      calc 4 * (N * d) = N * (4 * d) := by ring
        _ ≤ N * (s * s) := Nat.mul_le_mul_left _ h2
        _ ≤ N * N * (s * s) := Nat.mul_le_mul_right _ (Nat.le_mul_self N)
        _ = _ := by ring
    nlinarith
  have hnL : n ≤ 16 * (L * L) := by
    have h1 : (L + 1) * (L + 1) ≤ 4 * (L * L) := by nlinarith
    have h2 : s ≤ s * N := Nat.le_mul_of_pos_right _ hN
    have h3 : s * N ≤ 2 * (N * d) := by
      calc s * N ≤ (2 * d) * N := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    omega
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  -- the edge weight
  obtain ⟨t, ht⟩ : ∃ t, t = Real.tanh (betaC (d + 1)) := ⟨_, rfl⟩
  have htd : t = 1 / d := by
    rw [ht, tanh_betaC hΔ]; push_cast; ring
  have ht0 : 0 < t := by rw [htd]; positivity
  have ht1 : t ≤ 1 / 2 := by rw [htd]; exact one_div_le_one_div_of_le (by norm_num) hd
  have htd' : t * d = 1 := by rw [htd]; field_simp
  have htΔ : t * ((d + 1 : ℕ) : ℝ) = 1 + t := by push_cast; linarith
  have hLt : t * (L : ℝ) ^ 2 ≤ N := by
    have : (L : ℝ) * L ≤ N * d := by exact_mod_cast hL1
    calc t * (L : ℝ) ^ 2 = t * (L * L) := by ring
      _ ≤ t * (N * d) := by gcongr
      _ = N * (t * d) := by ring
      _ = N := by rw [htd', mul_one]
  obtain ⟨ρ, hρ⟩ := exists_lift (s := s) hs hN ht0 ht1 htΔ hL hLt
  -- the graph and the observable
  have hcard : Fintype.card (Fin s × Fin N) ≤ Fintype.card (Fin n) := by simpa using hsN
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  have z₀ : Fin s × Fin N := (⟨0, hs0⟩, ⟨0, hN⟩)
  have : Nonempty (Fin s × Fin N) := ⟨z₀⟩
  have hdeg : ∀ v, (liftGraph ρ).degree v = d + 1 := by
    intro v; rw [liftGraph_degree, hs]; rfl
  refine ⟨(liftGraph ρ).map ι, ?_, obs ι, dirichlet_obs_pos (isingWeight_pos _ _) ι z₀, ?_⟩
  · convert maxDegree_map (liftGraph ρ) hdeg ι
  have hvar : (L * (s * N) / 43 : ℝ) ≤
      variance (gibbs (isingWeight (betaC (d + 1)) ((liftGraph ρ).map ι))) (obs ι) := by
    rw [variance_ising, ← ht, ← Rr_eq]
    exact (le_div_iff₀ (Zr_pos ht0.le ρ)).2 hρ
  refine le_trans ?_ hvar
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdir := dirichlet_obs_le (isingWeight_pos (betaC (d + 1)) ((liftGraph ρ).map ι)) ι
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hdir
  push_cast at hdir
  have hsqrt : √(n : ℝ) ≤ 4 * L := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (n : ℝ) ≤ 16 * (L * L) := by exact_mod_cast hnL
    linarith
  have hdir0 := (dirichlet_obs_pos (isingWeight_pos (betaC (d + 1)) ((liftGraph ρ).map ι)) ι z₀).le
  rw [rpow_three_halves hn0]
  calc 1 / 688 * ((n : ℝ) * √n) * dirichlet (isingWeight (betaC (d + 1)) ((liftGraph ρ).map ι)) (obs ι)
      ≤ 1 / 688 * ((n : ℝ) * (4 * L)) * (4 * (s * N) / n) := by gcongr
    _ = L * (s * N) / 43 := by field_simp; norm_num

end CriticalMixing
