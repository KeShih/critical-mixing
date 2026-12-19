import CriticalMixing.Ising.Dense.Tracking

/-! # Separating a biased start from equilibrium -/

noncomputable section
open Matrix Finset
open scoped Classical ENNReal

namespace CriticalMixing.IsingDense
open Shared

variable {Ω : Type} [Fintype Ω]

def positiveSide (X : Ω → ℝ) (x : Ω) : ℝ := if 0 < X x then 1 else 0

lemma balanced {μ X : Ω → ℝ} (hμ : IsLaw μ) {f : Ω → Ω} (hf : Function.Involutive f)
    (h : ∀ x, μ (f x) = μ x) (hX : ∀ x, X (f x) = -X x) :
    mean μ (positiveSide X) ≤ 1 / 2 := by
  have he : mean μ (fun x => positiveSide X (f x)) = mean μ (positiveSide X) := by
    unfold mean
    let e : Ω ≃ Ω := ⟨f, f, hf, hf⟩
    have hh := Equiv.sum_comp e (fun x => μ x * positiveSide X x)
    change (∑ x, μ (f x) * positiveSide X (f x)) = _ at hh
    simpa only [h] using hh
  have hh : ∀ x, positiveSide X x + positiveSide X (f x) ≤ 1 := by
    intro x
    simp only [positiveSide, hX]
    split_ifs <;> linarith
  have hv := mean_mono hμ hh
  rw [mean_add, he, mean_const hμ] at hv
  linarith

lemma separated {p w g : ℝ} {X Y μ ν : Ω → ℝ} {k : ℕ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hhalf : mean μ (positiveSide X) ≤ 1 / 2)
    (hg : 0 < g) (hu : 0 ≤ (orbit p w k).1) (h2 : g ≤ (orbit p w k).1 ^ 2)
    (he : mean ν (errorAt p w X Y k) < g * (1 / 4)) :
    1 / 4 < tv ν μ := by
  have hm : ∀ x, g * (1 - positiveSide X x) ≤ errorAt p w X Y k x := by
    intro x
    unfold positiveSide errorAt
    split
    · simp only [sub_self, mul_zero]
      positivity
    · next h =>
      have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hu
      nlinarith only [h1, h2, sq_nonneg (X x), sq_nonneg (Y x - (orbit p w k).2)]
  have h := (mean_mono hν hm).trans_lt he
  rw [mean_mul_left, mean_sub, mean_const hν] at h
  have h3 := lt_of_mul_lt_mul_left h hg.le
  have htv : mean ν (positiveSide X) - mean μ (positiveSide X) ≤ tv ν μ :=
    sum_sub_le_tv hν hμ (fun x => by unfold positiveSide; split <;> norm_num)
      (fun x => by unfold positiveSide; split <;> norm_num)
  linarith

variable {n Δ : ℕ} {W : (Fin n → Bool) → ℝ}

lemma positive_weight (h : ∀ x, 0 < W x) : IsWeight W :=
  ⟨fun x => (h x).le, sum_pos (fun x _ => h x) univ_nonempty⟩

lemma positive_row [Nonempty (Fin n)] (h : ∀ x, 0 < W x) (x : Fin n → Bool) :
    IsLaw (glauber W x) := by
  simpa only [pow_one] using (suppLaw_row (positive_weight h) (h x).ne' 1).toIsLaw

theorem blocks_slow (hΔ : 3 ≤ Δ) (hn : Δ < n)
    (hW : ∀ x, 0 < W x) (hflip : ∀ x, W (fun i => !x i) = W x)
    {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwg : 1 - 2 * gap n Δ ≤ w)
    {X Y : (Fin n → Bool) → ℝ}
    (hX : Block (glauber W) (n : ℝ)⁻¹ 1 X Y)
    (hY : Block (glauber W) (n : ℝ)⁻¹ w Y X)
    (hodd : ∀ x, X (fun i => !x i) = -X x)
    (hx : X (fun _ => true) = 1) (hy : Y (fun _ => true) = w) :
    ENNReal.ofReal (1 / 8192 * antiRate n Δ) ≤ tmix W := by
  have h0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  have hp : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hp1 : (n : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ n by omega))
  have hμ := (positive_weight hW).gibbs_law.toIsLaw
  have half := balanced hμ (f := fun x i => !x i) (by intro x; funext i; simp)
    (by intro x; simp only [gibbs, hflip]) hodd
  let s : Fin n → Bool := fun _ => true
  have hl (m : ℕ) := (suppLaw_row (positive_weight hW) (hW s).ne' m).toIsLaw
  refine le_tmix fun k h => le_of_not_gt fun hk => ?_
  have hm := error_run hX hY hp (by linarith) (by rwa [abs_of_nonneg hw]) (positive_row hW)
    hx hy hl k
  have hpos := gap_pos h0 Δ
  have hu := (orbit_lower hp hp1 hpos (gap_le_half hΔ hn) hw hw1 hwg k).1
  have h1 := floorPath_pos (n : ℝ)⁻¹ hpos k
  have h2 := (floorPath_large h0 Δ k hk).trans (pow_le_pow_left₀ h1.le hu 2)
  exact (not_lt.mpr (h s (hW s))) (separated hμ (hl k) half (by positivity)
    (h1.le.trans hu) h2 (hm.trans_lt (time_noise h0 Δ hk)))

end CriticalMixing.IsingDense
