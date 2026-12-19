import CriticalMixing.HardCore.Lower.Padding

/-!
# `HardCoreSlow` from a statement about one random pairing

`BaseGood` asks for a pairing whose double cover has imbalance at least `(2ν)^3` with probability bounded
below, for `(d+1) (2ν)^4` labels. Padding gives every `n`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

open scoped Classical

namespace CriticalMixing.HCLower

/-- Some pairing puts a constant fraction of the weight on imbalance at least `(2ν)^3`. -/
def BaseGood : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ν0 : ℕ, ∀ d : ℕ, 2 ≤ d → ∀ ν : ℕ, ν0 ≤ ν →
    ∃ om : Equiv.Perm (Fin ((d + 1) * (2 * ν) ^ 4) × Fin (d + 1)), Function.Involutive om ∧
      c * ∑ S, ∑ T, wt (lam d) om S T ≤
        ∑ S, ∑ T, if T.card + (2 * ν) ^ 3 ≤ S.card then wt (lam d) om S T else 0

section Transport

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

lemma weight_comap (a : ℝ) (e : V ≃ W) (G : SimpleGraph V) (σ : W → Bool) :
    hardCoreWeight a (G.comap e.symm) σ = hardCoreWeight a G (σ ∘ e) := by
  unfold hardCoreWeight
  have hc : (univ.filter fun w => σ w = true).card
      = (univ.filter fun v => (σ ∘ e) v = true).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp e fun w => if σ w = true then 1 else 0).symm
  rw [hc]
  refine if_congr ⟨fun h u v huv => ?_, fun h u v huv => ?_⟩ rfl rfl
  · exact h (e u) (e v) (by simpa using huv)
  · have := h (e.symm u) (e.symm v) huv
    simpa using this

lemma sum_comap (e : V ≃ W) (F : (V → Bool) → ℝ) :
    ∑ σ : W → Bool, F (σ ∘ e) = ∑ σ, F σ :=
  Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl Bool)) F

end Transport

/-- The case of bounded `n / Δ`: the indicator of one vertex of a padded star. -/
lemma slow_small {n D : ℕ} (hD : 3 ≤ D) (hn : D < n) {a B c : ℝ} (ha : 0 < a)
    (hB : (n : ℝ) ≤ B * D) (hc0 : 0 ≤ c) (hc : c * √B ≤ 1) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = D ∧
      ∃ f : (Fin n → Bool) → ℝ, 0 < dirichlet (hardCoreWeight a G) f ∧
        c * (n * √((n : ℝ) / D)) * dirichlet (hardCoreWeight a G) f ≤
          variance (gibbs (hardCoreWeight a G)) f := by
  have hn0 : 0 < n := by omega
  let v : Fin n := ⟨0, hn0⟩
  refine ⟨star n D, star_maxDegree (by omega) hn, lin (Pi.single v 1), ?_, ?_⟩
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

/-- The mean imbalance vanishes by the exchange of the two sides. -/
lemma cover_mean {m D : ℕ} (a : ℝ) (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om) :
    ∑ σ, hardCoreWeight a (cover om h) σ * lin sgn σ = 0 := by
  have key : ∑ σ, hardCoreWeight a (cover om h) σ * lin sgn σ
      = ∑ p : Finset (Fin m) × Finset (Fin m),
          wt a om p.1 p.2 * ((p.1.card : ℝ) - p.2.card) := by
    rw [← (pairEquiv m).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cover_weight, lin_sgn]
  rw [key]
  have h2 := (Equiv.prodComm (Finset (Fin m)) (Finset (Fin m))).sum_comp
    fun p => wt a om p.1 p.2 * ((p.1.card : ℝ) - p.2.card)
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at h2
  have h3 : ∑ p : Finset (Fin m) × Finset (Fin m), wt a om p.2 p.1 * ((p.2.card : ℝ) - p.1.card)
      = -∑ p : Finset (Fin m) × Finset (Fin m), wt a om p.1 p.2 * ((p.1.card : ℝ) - p.2.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wt_comm a h p.2 p.1]; ring
  linarith

/-- Padding a good pairing to a graph on `Fin n`. -/
lemma slow_large {n m D : ℕ} (hD : 3 ≤ D) (hm : 0 < m) (hn : 2 * m + D + 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (om : Equiv.Perm (Fin m × Fin D)) (h : Function.Involutive om) {c : ℝ} {t : ℕ}
    (hgood : c * ∑ S, ∑ T, wt a om S T ≤
      ∑ S, ∑ T, if T.card + t ≤ S.card then wt a om S T else 0) :
    ∃ G : SimpleGraph (Fin n), G.maxDegree = D ∧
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
  refine ⟨G0.comap e.symm, ?_, lin ε', ?_, ?_, ?_⟩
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
theorem slow_of_base (hb : BaseGood) : HardCoreSlow := by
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
    obtain ⟨G, hG, f, hf0, hf1, hf2⟩ := slow_large (n := n) (by omega) hm
      (by have : 2 * ((d + 1) * (2 * ν) ^ 4) + (d + 1) + 1 ≤ n := hPj
          omega) ha om hom hgood
    refine ⟨G, hG, f, hf0, ?_⟩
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

end CriticalMixing.HCLower
