import CriticalMixing.Core.Interfaces
import CriticalMixing.Core.Entropy
import CriticalMixing.Core.Recursion
import CriticalMixing.Core.Slow

/-!
# The critical Ising model: from the two interfaces to the mixing time
-/

noncomputable section

open scoped ENNReal

namespace CriticalMixing

theorem natCeil_le_ofReal {x y : ℝ} (hx : 0 ≤ x) (h : x + 1 ≤ y) :
    ((⌈x⌉₊ : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal ((Nat.ceil_lt_add_one hx).le.trans h)

theorem isWeight_ising {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ) (G : SimpleGraph V) :
    IsWeight (isingWeight β G) where
  nonneg _ := (Real.exp_pos _).le
  pos := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

open scoped Classical in
theorem tmix_le_worstMix {n Δ : ℕ} (w : SimpleGraph (Fin n) → (Fin n → Bool) → ℝ)
    {G : SimpleGraph (Fin n)} (hG : G.maxDegree = Δ) : tmix (w G) ≤ worstMix n Δ w :=
  le_iSup₂_of_le G hG le_rfl

/-- A uniform entropy bound yields a mixing bound in single-site updates. -/
theorem tmix_of_ising_dissipation {n : ℕ} (hn : 0 < n) {w : (Fin n → Bool) → ℝ}
    (hw : IsWeight w) {c : ℝ} (hc : 0 < c)
    (hd : ∀ ν, IsLaw ν → c * kl ν (gibbs w) ^ (3 / 2 : ℝ) / √(n : ℝ) ≤ diss w ν) :
    tmix w ≤ ENNReal.ofReal ((8 / c + 1) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have e32 := rpow_three_halves hn0.le
  have h32 : 1 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hx : 0 ≤ 8 / c * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  refine (tmix_le ⌈8 / c * (n : ℝ) ^ (3 / 2 : ℝ)⌉₊ fun σ hσ => ?_).trans
    (natCeil_le_ofReal hx (by linarith))
  have hrow := suppLaw_row hw hσ.ne'
  refine tv_gibbs_le hw (hrow _) ?_
  refine small_of_rec (a := c / (n * √(n : ℝ))) (by positivity)
    (D := fun k => kl ((glauber w ^ k) σ) (gibbs w)) (fun k => kl_gibbs_nonneg hw (hrow k))
    (fun k => ?_) (le_trans (le_of_eq ?_) (Nat.le_ceil _))
  · rw [row_succ]
    refine (kl_step hw (hrow k)).trans ?_
    have h1 := hd _ (hrow k).toIsLaw
    rw [rpow_three_halves (kl_gibbs_nonneg hw (hrow k))] at h1
    have h2 := div_le_div_of_nonneg_right h1 hn0.le
    rw [Fintype.card_fin]
    have e : c / (n * √(n : ℝ)) * (kl ((glauber w ^ k) σ) (gibbs w) *
        √(kl ((glauber w ^ k) σ) (gibbs w))) = c * (kl ((glauber w ^ k) σ) (gibbs w) *
        √(kl ((glauber w ^ k) σ) (gibbs w))) / √(n : ℝ) / n := by field_simp
    rw [e]
    linarith
  · rw [e32]; field_simp

/-- **Reduction for the Ising model.** -/
theorem isingMixing_of : IsingDissipation → IsingSlow → IsingMixing := by
  rintro ⟨c, hc, hd⟩ ⟨c', hc', hs⟩
  refine ⟨c' / 2, 8 / c + 1, by positivity, by positivity, fun n Δ hΔ hn => ⟨?_, ?_⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨G, hG, f, hf, hR⟩ := hs n Δ hΔ hn
    have h1 := le_tmix_of_slow (isWeight_ising (betaC Δ) G) hf hR
    have h2 := tmix_le_worstMix (isingWeight (betaC Δ)) hG
    rw [div_mul_eq_mul_div]
    exact h1.trans h2
  · exact iSup₂_le fun G hG => tmix_of_ising_dissipation (by omega)
      (isWeight_ising _ G) hc (hd n Δ hΔ hn G hG.le)

end CriticalMixing
