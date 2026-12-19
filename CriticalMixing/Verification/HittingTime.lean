import CriticalMixing.Verification.Dynamics
import CriticalMixing.HardCore.Main

noncomputable section
open CriticalMixing
open scoped ENNReal Classical
namespace MixingAudit

variable {n Δ : ℕ}

/-- A finite upper bound on the extended-real infimum actually gives a
single integer time by which every legal start has mixed. -/
theorem first_hit {w : State n → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    tmix w ≤ ENNReal.ofReal R ↔
    ∃ k : ℕ, (k : ℝ) ≤ R ∧ ∀ x, 0 < w x → distance w k x ≤ 1/4 := by
  simp only [tv_eq]
  constructor
  · intro upper
    let Good := fun k : ℕ => ∀ x, 0 < w x → tv ((glauber w ^ k) x) (gibbs w) ≤ 1/4
    have someGood : ∃ k, Good k := by
      have h : tmix w < ⊤ := upper.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
      unfold tmix at h
      obtain ⟨k, h⟩ := iInf_lt_iff.mp h
      obtain ⟨hk, _⟩ := iInf_lt_iff.mp h
      exact ⟨k, hk⟩
    have minimal : (↑(Nat.find someGood) : ℝ≥0∞) ≤ tmix w := by
      refine le_iInf₂ fun k hk => ?_
      exact_mod_cast Nat.find_min' someGood (show Good k from hk)
    refine ⟨Nat.find someGood, ?_, Nat.find_spec someGood⟩
    apply (ENNReal.ofReal_le_ofReal_iff hR).mp
    rw [ENNReal.ofReal_natCast]
    exact minimal.trans upper
  · rintro ⟨k, hk, hall⟩
    apply (tmix_le k hall).trans
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk

/-- Recover one graph per parameter pair and actual counterexamples to mixing.
Halving the lower constant avoids relying on abstract attainment of a supremum. -/
theorem witness {w : Graph n → State n → ℝ} {r c : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ENNReal.ofReal (c * r) ≤ worstMix n Δ w) :
    ∃ G : Graph n, G.maxDegree = Δ ∧
      ∀ k : ℕ, (k : ℝ) < c/2 * r → ∃ x, 0 < w G x ∧ 1/4 < distance (w G) k x := by
  have cut : ENNReal.ofReal (c/2 * r) < ENNReal.ofReal (c * r) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hr)).2
      (mul_lt_mul_of_pos_right (by linarith) hr)
  have h' := cut.trans_le h
  simp only [worstMix, lt_iSup_iff] at h'
  obtain ⟨G, hG, hG'⟩ := h'
  refine ⟨G, hG, fun k hk => ?_⟩
  by_contra bad
  apply hG'.not_ge
  apply (first_hit (by positivity)).2
  exact ⟨k, hk.le, fun x hx => le_of_not_gt fun hx' => bad ⟨x,hx,hx'⟩⟩

/-- The Ising reduction uses only the upper degree cap in the upper bound. -/
theorem isingUpperCap :
    ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
      ∀ G : Graph n, G.maxDegree ≤ Δ →
        tmix (isingWeight (betaC Δ) G) ≤ ENNReal.ofReal (C * isingRate n Δ) := by
  obtain ⟨c,hc,hd⟩ := isingDissipation
  refine ⟨8/c+1, by positivity, fun n Δ hΔ hn G hG => ?_⟩
  unfold isingRate
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set w := isingWeight (betaC Δ) G
  have hw : IsWeight w := isWeight_ising _ G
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
    have h1 := hd n Δ hΔ hn G hG _ (hrow k).toIsLaw
    rw [rpow_three_halves (kl_gibbs_nonneg hw (hrow k))] at h1
    have h2 := div_le_div_of_nonneg_right h1 hn0.le
    rw [Fintype.card_fin]
    have e : c / (n * √(n : ℝ)) * (kl ((glauber w ^ k) σ) (gibbs w) *
        √(kl ((glauber w ^ k) σ) (gibbs w))) = c * (kl ((glauber w ^ k) σ) (gibbs w) *
        √(kl ((glauber w ^ k) σ) (gibbs w))) / √(n : ℝ) / n := by field_simp
    rw [e]
    linarith
  · rw [e32]; field_simp

theorem hardCoreUpperCap :
    ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
      ∀ G : Graph n, G.maxDegree ≤ Δ →
        tmix (hardCoreWeight (lambdaC Δ) G) ≤ ENNReal.ofReal (C * hardCoreRate n Δ) := by
  obtain ⟨c,hc,hd⟩ := HardCoreUpper.hardCoreDissipationWeak
  refine ⟨16/c+2, by positivity, fun n Δ hΔ hn G hG => ?_⟩
  rw [rate_eq]
  exact hardCore_upper_weak hc hΔ hn G (hd n Δ hΔ hn G hG)

theorem isingSharp : Sharp ising isingRate := by
  obtain ⟨c, _, hc, _, lower⟩ := CriticalMixing.isingMixing
  obtain ⟨C,hC,upper⟩ := isingUpperCap
  refine ⟨c/2,C,by positivity,hC,fun n Δ hΔ hn => ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrate : 0 < isingRate n Δ := by unfold isingRate; positivity
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have heq : ising n Δ = isingWeight (betaC Δ) := funext (ising_eq hΔ)
  rw [heq]
  refine ⟨fun G hG => ?_, witness hc hrate (lower n Δ hΔ hn).1⟩
  exact ⟨valid (isWeight_ising _ G), (first_hit (mul_pos hC hrate).le).1 (upper n Δ hΔ hn G hG)⟩

theorem hardCoreSharp : Sharp hardCore hardCoreRate := by
  obtain ⟨c, _, hc, _, lower⟩ := CriticalMixing.hardCoreMixing
  obtain ⟨C,hC,upper⟩ := hardCoreUpperCap
  refine ⟨c/2,C,by positivity,hC,fun n Δ hΔ hn => ?_⟩
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog := Real.log_pos hn1
  have hrate : 0 < hardCoreRate n Δ := by rw [rate_eq]; positivity
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have heq : hardCore n Δ = hardCoreWeight (lambdaC Δ) := funext (hardCore_eq hΔ)
  rw [heq]
  refine ⟨fun G hG => ?_, witness hc hrate ?_⟩
  · exact ⟨valid (isWeight_hardCore (lambdaC_pos hΔ) G),
      (first_hit (mul_pos hC hrate).le).1 (upper n Δ hΔ hn G hG)⟩
  · rw [rate_eq]
    exact (lower n Δ hΔ hn).1

end MixingAudit
