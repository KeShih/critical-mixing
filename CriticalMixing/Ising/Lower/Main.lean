import CriticalMixing.Core.Interfaces
import CriticalMixing.Ising.Lower.Annealed
import CriticalMixing.Ising.Lower.Observable

/-!
# A slow observable for the critical Ising model

We lift `K_{Δ+1}` for the ferromagnetic model and `K_{Δ,Δ}` for the antiferromagnetic
model. In the latter case the resulting graph admits a spin flip on one side.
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
    rw [← Real.exp_natCast_mul, betaC]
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


open scoped Classical

/-- A regular lift with a large second moment. Isolated vertices fill any unused sites. -/
theorem good_lift [base : LiftBase] {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : baseSize Δ ≤ n) :
    ∃ (s N : ℕ) (ρ : Lift s N) (ι : (Fin s × Fin N) ↪ Fin n), Nonempty (Fin s × Fin N) ∧
      (∀ z, (liftGraph ρ).degree z = Δ) ∧
      √(n : ℝ) * (s * N) / 576 ≤
        variance (gibbs (isingWeight (betaC Δ) ((liftGraph ρ).map ι))) (obs ι) := by
  obtain ⟨s, hs⟩ : ∃ s, s = baseSize Δ := ⟨_, rfl⟩
  have hcases := baseSize_cases Δ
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
    have h2 : 4 * d ≤ s * s := by
      have : d + 2 ≤ s := by omega
      nlinarith
    have h3 : 4 * (N * d) ≤ (s * N) * (s * N) := by
      calc 4 * (N * d) = N * (4 * d) := by ring
        _ ≤ N * (s * s) := Nat.mul_le_mul_left _ h2
        _ ≤ N * N * (s * s) := Nat.mul_le_mul_right _ (Nat.le_mul_self N)
        _ = _ := by ring
    nlinarith
  have hnL : n ≤ 36 * (L * L) := by
    have h1 : (L + 1) * (L + 1) ≤ 4 * (L * L) := by nlinarith
    have h2 : s ≤ s * N := Nat.le_mul_of_pos_right _ hN
    have h3 : s * N ≤ 3 * (N * d) := by
      calc s * N ≤ (3 * d) * N := Nat.mul_le_mul_right _ (by omega)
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
  refine ⟨s, N, ρ, ι, ⟨(⟨0, hs0⟩, ⟨0, hN⟩)⟩, liftGraph_degree hs ρ, ?_⟩
  have : Nonempty (Fin s × Fin N) := ⟨(⟨0, hs0⟩, ⟨0, hN⟩)⟩
  have hvar : (L * (s * N) / 96 : ℝ) ≤
      variance (gibbs (isingWeight (betaC (d + 1)) ((liftGraph ρ).map ι))) (obs ι) := by
    rw [variance_ising, ← ht, ← Rr_eq]
    exact (le_div_iff₀ (Zr_pos ht0.le ρ)).2 hρ
  refine le_trans ?_ hvar
  have hsqrt : √(n : ℝ) ≤ 6 * L := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (n : ℝ) ≤ 36 * (L * L) := by exact_mod_cast hnL
    linarith
  calc √(n : ℝ) * (s * N) / 576 ≤ (6 * L) * (s * N) / 576 := by gcongr
    _ = L * (s * N) / 96 := by ring

theorem slow_lift [base : LiftBase] {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : baseSize Δ ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧
      (base.bipartite = true → ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (isingWeight (betaC Δ) G) f ∧
        1 / 2304 * (n : ℝ) ^ (3 / 2 : ℝ) * dirichlet (isingWeight (betaC Δ) G) f ≤
          variance (gibbs (isingWeight (betaC Δ) G)) f := by
  obtain ⟨s, N, ρ, ι, hne, hdeg, hvar⟩ := good_lift hΔ hn
  obtain ⟨z₀⟩ := hne
  have : Nonempty (Fin s × Fin N) := ⟨z₀⟩
  refine ⟨(liftGraph ρ).map ι, ?_, ?_, obs ι, dirichlet_obs_pos (isingWeight_pos _ _) ι z₀, ?_⟩
  · convert maxDegree_map (liftGraph ρ) hdeg ι
  · intro hb
    refine ⟨Function.extend ι (fun z => side z.1) (fun _ => false), ?_⟩
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
    rw [ι.injective.extend_apply, ι.injective.extend_apply]
    simpa only [adjacent, hb, ite_true] using (liftGraph_adj ρ x y).mp hxy |>.1
  refine le_trans ?_ hvar
  have hcases := baseSize_cases Δ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdir := dirichlet_obs_le (isingWeight_pos (betaC Δ) ((liftGraph ρ).map ι)) ι
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hdir
  push_cast at hdir
  have hdir0 := (dirichlet_obs_pos (isingWeight_pos (betaC Δ) ((liftGraph ρ).map ι)) ι z₀).le
  rw [rpow_three_halves hn0]
  calc 1 / 2304 * ((n : ℝ) * √n) * dirichlet (isingWeight (betaC Δ) ((liftGraph ρ).map ι)) (obs ι)
      ≤ 1 / 2304 * ((n : ℝ) * √(n : ℝ)) * (4 * (s * N) / n) := by gcongr
    _ = √(n : ℝ) * (s * N) / 576 := by field_simp; ring

end IsingLower

/-- A slow observable at the ferromagnetic critical point. -/
theorem isingSlow : IsingSlow := by
  let base : IsingLower.LiftBase := ⟨false⟩
  refine ⟨1 / 2304, by norm_num, fun n Δ hΔ hn => ?_⟩
  obtain ⟨G, hG, _, hf⟩ := IsingLower.slow_lift hΔ (n := n) (by change Δ + 1 ≤ n; omega)
  exact ⟨G, hG, hf⟩

end CriticalMixing
