import CriticalMixing.Verification.HittingTime
import CriticalMixing.Verification.Variants

/-! Keep the two-colourings throughout the graph constructions in
HardCore/Lower/Reduction.lean and Core/Coupon.lean. The original witness
theorems existentially hide the graphs, so we carry the colouring at their
construction sites. The degree split follows Core/HardCoreWeak.lean. -/
noncomputable section
open Finset
open scoped Classical ENNReal
namespace CriticalMixing.HCLower.BiAudit

def Two {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v

theorem star_two (n D : ℕ) : Two (star n D) := by
  refine ⟨fun i => decide (i.val = 0), ?_⟩
  intro u v h
  rcases h with h|h
  · simp [h.1, Nat.ne_of_gt h.2.1]
  · simp [h.1, Nat.ne_of_gt h.2.1]

theorem sum_two {U W : Type} {G : SimpleGraph U} {H : SimpleGraph W}
    (h : Two G) (k : Two H) : Two (dsum G H) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨Sum.elim c d, ?_⟩
  rintro u v (⟨a,b,rfl,rfl,hab⟩ | ⟨a,b,rfl,rfl,hab⟩)
  · exact hc a b hab
  · exact hd a b hab

def Slow : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ Two G ∧
    ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (hardCoreWeight (lambdaC Δ) G) f ∧
      c * (n * √((n : ℝ) / Δ)) * dirichlet (hardCoreWeight (lambdaC Δ) G) f ≤
        variance (gibbs (hardCoreWeight (lambdaC Δ) G)) f

lemma slow_small {n D : ℕ} (hD : 3 ≤ D) (hn : D < n) {a B c : ℝ} (ha : 0 < a)
    (hB : (n : ℝ) ≤ B * D) (hc0 : 0 ≤ c) (hc : c * √B ≤ 1) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = D ∧ Two G ∧
      ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (hardCoreWeight a G) f ∧
        c * (n * √((n : ℝ) / D)) * dirichlet (hardCoreWeight a G) f ≤
          variance (gibbs (hardCoreWeight a G)) f := by
  have hn0 : 0 < n := by omega
  let v : Fin n := ⟨0, hn0⟩
  refine ⟨star n D, star_maxDegree (by omega) hn, star_two n D, lin (Pi.single v 1), ?_, ?_⟩
  · exact dirichlet_lin_pos ha _ _ (v := v) (by simp)
  · have hpos := dirichlet_lin_pos ha (star n D) (Pi.single v (1 : ℝ)) (v := v) (by simp)
    have h1 := single_vertex ha (star n D) v
    rw [Fintype.card_fin] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have h2 : √((n : ℝ) / D) ≤ √B := by
      apply Real.sqrt_le_sqrt; rw [div_le_iff₀ hD0]; exact hB
    have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc c * (n * √((n : ℝ) / D)) ≤ c * (n * √B) := by gcongr
      _ = n * (c * √B) := by ring
      _ ≤ n * 1 := by gcongr
      _ = n := mul_one _

lemma slow_large {n m D : ℕ} (hD : 3 ≤ D) (hm : 0 < m) (hn : 2 * m + D + 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om) {c : ℝ} {t : ℕ}
    (hgood : c * ∑ S, ∑ T, wt a om S T ≤
      ∑ S, ∑ T, if T.card + t ≤ S.card then wt a om S T else 0) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = D ∧ Two G ∧
      ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (hardCoreWeight a G) f ∧
        dirichlet (hardCoreWeight a G) f ≤ a * (2 * m) / n ∧
        c * (t : ℝ) ^ 2 ≤ variance (gibbs (hardCoreWeight a G)) f := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * m + r := ⟨n - 2 * m, by omega⟩
  have hDr : D < r := by omega
  let G0 := dsum (cover om h) (star r D)
  have hcard : Fintype.card ((Fin m × Bool) ⊕ Fin r) = n := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    omega
  let e : (Fin m × Bool) ⊕ Fin r ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let ε : (Fin m × Bool) ⊕ Fin r → ℝ := Sum.elim sgn 0
  let ε' : Fin n → ℝ := fun v => ε (e.symm v)
  have hlin : ∀ σ : Fin n → Bool, lin ε' σ = lin sgn ((σ ∘ e) ∘ Sum.inl) := by
    intro σ
    unfold lin
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [ε', ε]
  have hsum : ∀ F : (Fin m × Bool → Bool) → ℝ,
      ∑ σ : Fin n → Bool, hardCoreWeight a (G0.comap e.symm) σ * F ((σ ∘ e) ∘ Sum.inl)
        = (∑ σ, hardCoreWeight a (cover om h) σ * F σ) * ∑ σ, hardCoreWeight a (star r D) σ := by
    intro F
    rw [← dsum_sum, ← sum_comap e]
    exact Finset.sum_congr rfl fun σ _ => by rw [weight_comap]
  have hpair : ∀ F : Finset (Fin m) → Finset (Fin m) → ℝ,
      ∑ σ, hardCoreWeight a (cover om h) σ * F (pairEquiv m σ).1 (pairEquiv m σ).2
        = ∑ S, ∑ T, wt a om S T * F S T := by
    intro F
    rw [← Fintype.sum_prod_type' (f := fun S T => wt a om S T * F S T), ← (pairEquiv m).sum_comp]
    exact Finset.sum_congr rfl fun σ _ => by rw [cover_weight]
  have hb : Two (cover om h) := ⟨Prod.snd, fun _ _ ha => ha.1⟩
  obtain ⟨side, hside⟩ := sum_two hb (star_two r D)
  have hb' : Two (G0.comap e.symm) :=
    ⟨fun i => side (e.symm i), fun u v hu => hside _ _ hu⟩
  refine ⟨G0.comap e.symm, ?_, hb', lin ε', ?_, ?_, ?_⟩
  · have hiso : (G0.comap e.symm).maxDegree = G0.maxDegree := by
      convert (SimpleGraph.Iso.comap e.symm G0).maxDegree_eq
    refine Eq.trans (b := G0.maxDegree) (by convert hiso) ?_
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_) ?_
    · rintro (x | x)
      · rw [dsum_degree_inl]; exact cover_degree om h x
      · rw [dsum_degree_inr]; exact star_degree_le (by omega) x
    · refine le_trans ?_ (SimpleGraph.degree_le_maxDegree _ (Sum.inr ⟨0, by omega⟩))
      rw [dsum_degree_inr]; exact le_star_degree hDr
  · refine dirichlet_lin_pos ha _ _ (v := e (Sum.inl (⟨0, hm⟩, true))) ?_
    simp [ε', ε, sgn]
  · have h1 := dirichlet_lin_le ha (G0.comap e.symm) ε'
    rw [Fintype.card_fin] at h1
    have h2 : ∑ v, ε' v ^ 2 = 2 * m := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have : ∀ x : Fin m × Bool, sgn x ^ 2 = 1 := by
        intro x; unfold sgn; split_ifs <;> norm_num
      simp [ε', ε, this, mul_comm]
    rwa [h2] at h1
  · refine variance_ge ha _ _ (Nat.cast_nonneg t) ?_ ?_
    · rw [Finset.sum_congr rfl fun σ _ => by rw [hlin σ], hsum (lin sgn), cover_mean, zero_mul]
    · have h1 := hsum fun _ => 1
      have h2 := hsum fun σ => if (t : ℝ) ≤ lin sgn σ then 1 else 0
      simp only [mul_one] at h1
      have h3 : ∀ σ : Fin n → Bool, (if (t : ℝ) ≤ lin ε' σ then
          hardCoreWeight a (G0.comap e.symm) σ else 0)
          = hardCoreWeight a (G0.comap e.symm) σ *
            (if (t : ℝ) ≤ lin sgn ((σ ∘ e) ∘ Sum.inl) then 1 else 0) := by
        intro σ; rw [hlin, mul_ite, mul_one, mul_zero]
      rw [h1, Finset.sum_congr rfl fun σ _ => h3 σ, h2, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (part_pos ha _).le
      have h4 := hpair fun _ _ => 1
      have h5 := hpair fun S T => if T.card + t ≤ S.card then 1 else 0
      simp only [mul_one] at h4
      simp only [mul_ite, mul_one, mul_zero] at h5
      rw [h4]
      refine hgood.trans (le_of_eq ?_)
      rw [← h5]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_ite, mul_one, mul_zero, lin_sgn]
      refine if_congr ?_ rfl rfl
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast Iff.rfl

/-- The reduction. -/
theorem slow_of_base (hb : BaseGood) : Slow := by
  obtain ⟨c, hc, ν0, H⟩ := hb
  set ν1 := max ν0 1 with hν1
  set B : ℝ := 32 * (ν1 : ℝ) ^ 4 + 1 with hB
  have hB1 : 0 < B := by positivity
  refine ⟨min (c / 300) (1 / √B), by positivity, fun n Δ hΔ hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  rw [lambdaC_succ]
  have ha := lam_pos hd
  have hc'0 : 0 ≤ min (c / 300) (1 / √B) := by positivity
  let P : ℕ → Prop := fun ν => 2 * ((d + 1) * (2 * ν) ^ 4) + (d + 1) + 1 ≤ n
  by_cases hP : P ν1
  · -- the largest admissible `ν`
    have hex : ∃ k, ¬P (ν1 + k) := by
      refine ⟨n, fun h => ?_⟩
      have h1 : ν1 + n ≤ (2 * (ν1 + n)) ^ 4 := by
        have : 2 * (ν1 + n) ≤ (2 * (ν1 + n)) ^ 4 := Nat.le_self_pow (by norm_num) _
        omega
      have h2 : (2 * (ν1 + n)) ^ 4 ≤ (d + 1) * (2 * (ν1 + n)) ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : 2 * ((d + 1) * (2 * (ν1 + n)) ^ 4) + (d + 1) + 1 ≤ n := h
      omega
    have hk := Nat.find_spec hex
    have hkmin := fun j => Nat.find_min hex (m := j)
    set k := Nat.find hex with hkdef
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0] at hk; exact hk hP
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hPj : P (ν1 + j) := not_not.mp (hkmin j (by omega))
    rw [hj] at hk
    set ν := ν1 + j with hν
    have hν1' : 1 ≤ ν := by omega
    obtain ⟨om, hom, hgood⟩ := H d hd ν (by omega)
    have hm : 0 < (d + 1) * (2 * ν) ^ 4 := by positivity
    obtain ⟨G, hG, hbi, f, hf0, hf1, hf2⟩ := slow_large (n := n) (by omega) hm
      (by have : 2 * ((d + 1) * (2 * ν) ^ 4) + (d + 1) + 1 ≤ n := hPj
          omega) ha om hom hgood
    refine ⟨G, hG, hbi, f, hf0, ?_⟩
    refine le_trans ?_ hf2
    have hnlt : n < 2 * ((d + 1) * (2 * (ν + 1)) ^ 4) + (d + 1) + 1 := by
      by_contra h; exact hk (by show _ ≤ n; have : ν1 + (j + 1) = ν + 1 := by omega
                                rw [this]; omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hD0 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1'
    have hnr : (n : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ (23 * (ν : ℝ) ^ 2) ^ 2 := by
      rw [div_le_iff₀ hD0]
      have h1 : (n : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ) * (2 * (ν + 1)) ^ 4) + ((d + 1 : ℕ) : ℝ) := by
        have : n ≤ 2 * ((d + 1) * (2 * (ν + 1)) ^ 4) + (d + 1) := by omega
        exact_mod_cast this
      have h2 : (2 * ((ν : ℝ) + 1)) ^ 4 ≤ (4 * ν) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h3 : (1 : ℝ) ≤ (ν : ℝ) ^ 4 := one_le_pow₀ hνr
      nlinarith
    have hsq : √((n : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ 23 * (ν : ℝ) ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 23 * (ν : ℝ) ^ 2)]
      exact Real.sqrt_le_sqrt hnr
    have hlam := lam_mul_le hd
    calc min (c / 300) (1 / √B) * (n * √((n : ℝ) / ((d + 1 : ℕ) : ℝ))) *
          dirichlet (hardCoreWeight (lam d) G) f
        ≤ c / 300 * (n * (23 * (ν : ℝ) ^ 2)) *
            (lam d * (2 * ((d + 1) * (2 * ν) ^ 4 : ℕ)) / n) := by
          gcongr
          exact min_le_left _ _
      _ = c / 300 * (23 * (ν : ℝ) ^ 2) * (2 * (2 * ν) ^ 4) * (lam d * (d + 1)) := by
          push_cast; field_simp
      _ ≤ c / 300 * (23 * (ν : ℝ) ^ 2) * (2 * (2 * ν) ^ 4) * 24 := by gcongr
      _ ≤ c * (((2 * ν) ^ 3 : ℕ) : ℝ) ^ 2 := by
          push_cast
          have : 0 ≤ c * (ν : ℝ) ^ 6 := by positivity
          nlinarith
  · have hB2 : (n : ℝ) ≤ B * ((d + 1 : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * ((d + 1) * (2 * ν1) ^ 4) + (d + 1) := by
        have : ¬(2 * ((d + 1) * (2 * ν1) ^ 4) + (d + 1) + 1 ≤ n) := hP
        omega
      have h2 : (n : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ) * (2 * ν1) ^ 4) + ((d + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [hB]; nlinarith
    refine slow_small (by omega) hn ha hB2 hc'0 ?_
    have hs : 0 < √B := Real.sqrt_pos.mpr hB1
    calc min (c / 300) (1 / √B) * √B ≤ 1 / √B * √B := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp

theorem slow : Slow := by
  obtain ⟨_, hc, hc1, H⟩ := oneVar
  exact slow_of_base (baseGood_of_avg (upperAvg_of hc hc1 H) lowerAvg)

end CriticalMixing.HCLower.BiAudit

namespace CriticalMixing.BiAudit
open HCLower.BiAudit

def Coupon : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n → (n : ℝ) ≤ Δ * Real.log n ^ 2 →
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ Two G ∧
      ENNReal.ofReal (c * (n * Real.log n)) ≤ tmix (hardCoreWeight (lambdaC Δ) G)

theorem coupon : Coupon := by
  have hstar : ∀ n D, Two (star n D) := by
    intro n D
    refine ⟨fun i => decide (i.val = 0), ?_⟩
    intro u v h
    rcases h with h|h
    · simp [h.1, Nat.ne_of_gt h.2.1]
    · simp [h.1, Nat.ne_of_gt h.2.1]
  refine ⟨1 / 10 ^ 16, by positivity, fun n Δ hΔ hn h => ⟨star n Δ, star_maxDegree (by omega) hn,
    hstar n Δ, le_tmix fun k hk => ?_⟩⟩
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


theorem lower :
    ∃ b : ℝ, 0 < b ∧ ∀ n Δ : ℕ, 3 ≤ Δ → Δ < n →
    ∃ G : SimpleGraph (Fin n), G.maxDegree = Δ ∧ Two G ∧
      ENNReal.ofReal (b * (n * Real.log n + n * √((n : ℝ) / Δ))) ≤
        tmix (hardCoreWeight (lambdaC Δ) G) := by
  obtain ⟨c', hc', hs⟩ := slow
  obtain ⟨c'', hc'', hp⟩ := coupon
  refine ⟨min (c' / 4) (c'' / 2), by positivity, fun n Δ hΔ hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlog := one_le_log (by omega : 4 ≤ n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hm1 := min_le_left (c' / 4) (c'' / 2)
  have hm2 := min_le_right (c' / 4) (c'' / 2)
  set s := √((n : ℝ) / Δ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsum : 0 ≤ (n : ℝ) * Real.log n + n * s := by positivity
  rcases le_total (n : ℝ) (Δ * Real.log n ^ 2) with h | h
  · obtain ⟨G, hG, hbi, hR⟩ := hp n Δ hΔ hn h
    refine ⟨G,hG,hbi,le_trans (ENNReal.ofReal_le_ofReal ?_) hR⟩
    have h1 : s ≤ Real.log n := by
      rw [hsdef, Real.sqrt_le_left (by linarith), div_le_iff₀ hΔ0]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 := mul_le_mul_of_nonneg_right hm2 hsum
    have h4 := mul_le_mul_of_nonneg_left h2 hc''.le
    linarith
  · obtain ⟨G, hG, hbi, f, hf, hR⟩ := hs n Δ hΔ hn
    have h5 := le_tmix_of_slow (isWeight_hardCore (lambdaC_pos hΔ) G) hf hR
    refine ⟨G,hG,hbi,le_trans (ENNReal.ofReal_le_ofReal ?_) h5⟩
    have h1 : Real.log n ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hΔ0]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 := mul_le_mul_of_nonneg_right hm1 hsum
    have h4 := mul_le_mul_of_nonneg_left h2 hc'.le
    linarith


end CriticalMixing.BiAudit

namespace MixingAudit
open CriticalMixing

theorem bipartiteLower : BipartiteLower := by
  obtain ⟨b,hb,h⟩ := CriticalMixing.BiAudit.lower
  refine ⟨b, hb, fun n Δ hΔ hn => ?_⟩
  obtain ⟨G,hG,ht,hlo⟩ := h n Δ hΔ hn
  refine ⟨G,hG,ht,fun k hk => ?_⟩
  rw [rate_eq] at hk
  rw [hardCore_eq hΔ]
  by_contra bad
  have hm := tmix_le (w := hardCoreWeight (lambdaC Δ) G) k
    (fun x hx => by rw [← tv_eq]; exact le_of_not_gt fun hp => bad ⟨x,hx,hp⟩)
  have hlt := (ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg k).trans_lt hk)).2 hk
  rw [ENNReal.ofReal_natCast] at hlt
  exact (hlt.trans_le hlo).not_ge hm

end MixingAudit
