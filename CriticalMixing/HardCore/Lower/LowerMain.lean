import CriticalMixing.HardCore.Lower.Average
import CriticalMixing.HardCore.Lower.FixedLower
import CriticalMixing.HardCore.Lower.WLower

/-!
# The lower bound (W)

`LowerAvg`: the average over pairings of the weight of imbalance at least `(2ν)^3` is at least of order `ν Λ^m`.
-/

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

/-- At least a quarter of the `l`-sets meet `S` in at most half of its points. -/
lemma count_small_inter {m : ℕ} (S : Finset (Fin m)) {l : ℕ} (hl : 3 * l ≤ m) :
    (m.choose l : ℝ) / 4 ≤
      (((powersetCard l (univ : Finset (Fin m))).filter
        fun T => 2 * (S ∩ T).card ≤ S.card).card : ℝ) := by
  set k := S.card with hk
  have hkm : k ≤ m := by rw [hk]; exact (Finset.card_le_univ S).trans (by simp)
  have h1 := hyp_markov (P := k) (R := m - k) (K := l) (T := k / 2) (by
    have h2 : k + (m - k) = m := by omega
    have h3 : k ≤ 2 * (k / 2 + 1) := by omega
    rw [h2]
    calc 4 * (k * l) ≤ 4 * (2 * (k / 2 + 1) * l) := by gcongr
      _ = (k / 2 + 1) * (8 * l) := by ring
      _ ≤ (k / 2 + 1) * (3 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  rw [show k + (m - k) = m by omega] at h1
  refine h1.trans ?_
  have h4 : ((powersetCard l (univ : Finset (Fin m))).filter fun T => 2 * (S ∩ T).card ≤ k).card
      = ∑ s ∈ (range (l + 1)).filter (fun s => s ≤ k / 2), (imgs S ∅ l s).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun T => (S ∩ T).card)
      (t := (range (l + 1)).filter (fun s => s ≤ k / 2))]
    · refine Finset.sum_congr rfl fun s hs => ?_
      simp only [mem_filter, mem_range] at hs
      congr 1
      ext T
      simp only [imgs, mem_filter, mem_powersetCard, subset_univ, true_and, mem_univ,
        Finset.disjoint_empty_right, and_true]
      constructor
      · rintro ⟨⟨a1, -⟩, a3⟩; exact ⟨a1, a3⟩
      · rintro ⟨a1, a3⟩; exact ⟨⟨a1, by omega⟩, a3⟩
    · intro T hT
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hT
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      omega
  rw [h4, Nat.cast_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
  simp only [mem_filter, mem_range] at hs
  rw [card_imgs S ∅ (by omega)]
  unfold hyp
  rw [Finset.sdiff_empty, Finset.union_empty, Finset.card_compl, Fintype.card_fin, ← hk]
  push_cast; rfl

variable {d ν : ℕ}

/-- The average weight with prescribed sizes in the window. -/
lemma pair_lower (hd : 2 ≤ d) {M k l : ℕ} (hMν : M = (2 * ν) ^ 4) (hM : 8 ≤ M) (hk : M ≤ k)
    (hk' : 8 * k ≤ 9 * M) (hl : l ≤ M) (hkl : 2 * M ≤ k + l)
    (hp : (M : ℝ) * (((k : ℝ) - M) / M) ^ 4 ≤ 16)
    (hq : (M : ℝ) * (((k : ℝ) + l - 2 * M) / M) ^ 2 ≤ 1) :
    Real.exp (-38) * ((2 * hh d ν)! * Lam d ^ mm d ν) ≤
      2074746 * 1000 * M * ∑ S ∈ powersetCard k (univ : Finset (Fin (mm d ν))),
        ∑ T ∈ powersetCard l (univ : Finset (Fin (mm d ν))),
          ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by
  have hm : mm d ν = (d + 1) * M := by rw [hMν]
  have hhm : 2 * hh d ν = (d + 1) * M * (d + 1) := by rw [← mm_mul, hm]
  have h3M : 3 * M ≤ mm d ν := by rw [hm]; exact Nat.mul_le_mul_right M (by omega)
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  set F := ((2 * hh d ν)! : ℝ) with hF
  have hF0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  set C4 := ((2 * hh d ν).choose (k * (d + 1)) : ℝ) with hC4
  have hKh : k * (d + 1) ≤ hh d ν := by
    have : 2 * (k * (d + 1)) ≤ 2 * hh d ν := by
      rw [hhm]
      calc 2 * (k * (d + 1)) = (2 * k) * (d + 1) := by ring
        _ ≤ ((d + 1) * M) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hC4pos : 0 < C4 := by
    rw [hC4]; exact_mod_cast Nat.choose_pos (by omega)
  set C3 := ((((d + 1) * M - l) * (d + 1)).choose (k * (d + 1)) : ℝ) with hC3
  have hC30 : 0 ≤ C3 := Nat.cast_nonneg _
  -- fixed sets
  have hfix : ∀ S ∈ powersetCard k (univ : Finset (Fin (mm d ν))),
      ∀ T ∈ (powersetCard l (univ : Finset (Fin (mm d ν)))).filter
        (fun T => 2 * (S ∩ T).card ≤ S.card),
      lam d ^ (k + l) * (C3 * F / (118584 * C4)) ≤ ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by
    intro S hS T hT
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨-, hT1⟩, hT2⟩ := hT
    have hS1 := hS.2
    rw [hS1] at hT2
    have hs1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
    have key := fixed_lower (s := (S ∩ T).card) hd hM hk hk' hl (by omega) hT2 hhm
    rw [avg_fixed (mm_mul d ν) (lam d) S T (by rw [hS1]; exact hKh), hS1, hT1]
    have i1 : (S \ T).card = k - (S ∩ T).card := by
      have := Finset.card_sdiff_add_card_inter S T; omega
    have i2 : (S ∪ T)ᶜ.card = (d + 1) * M - (k + l - (S ∩ T).card) := by
      have := Finset.card_union_add_card_inter S T
      rw [Finset.card_compl, Fintype.card_fin, ← hm]; omega
    rw [i1, i2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc C3 * F ≤ _ := key
      _ = _ := by ring
  -- sum over `T`, then over `S`
  have hsumT : ∀ S ∈ powersetCard k (univ : Finset (Fin (mm d ν))),
      ((mm d ν).choose l : ℝ) / 4 * (lam d ^ (k + l) * (C3 * F / (118584 * C4))) ≤
        ∑ T ∈ powersetCard l (univ : Finset (Fin (mm d ν))),
          ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by
    intro S hS
    have hcnt := count_small_inter S (l := l) (by omega)
    have hnn : ∀ T : Finset (Fin (mm d ν)), 0 ≤ ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by
      intro T; refine Finset.sum_nonneg fun e _ => ?_
      unfold wt; split_ifs <;> positivity
    calc _ ≤ (((powersetCard l (univ : Finset (Fin (mm d ν)))).filter
            fun T => 2 * (S ∩ T).card ≤ S.card).card : ℝ) *
              (lam d ^ (k + l) * (C3 * F / (118584 * C4))) := by gcongr
      _ = ∑ T ∈ (powersetCard l (univ : Finset (Fin (mm d ν)))).filter
            (fun T => 2 * (S ∩ T).card ≤ S.card), lam d ^ (k + l) * (C3 * F / (118584 * C4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ (powersetCard l (univ : Finset (Fin (mm d ν)))).filter
            (fun T => 2 * (S ∩ T).card ≤ S.card), ∑ e : Pairings d ν, wt (lam d) (pr e) S T :=
          Finset.sum_le_sum (hfix S hS)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ => hnn T
  have hsumS := Finset.sum_le_sum hsumT
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumS
  -- the first moment
  have hw := w_lower hd hM hk (by omega) hl hkl hp hq
  rw [← hhm, ← hm] at hw
  have hw' : Lam d ^ mm d ν * Real.exp (-38) ≤
      4374 * M * (((mm d ν).choose k : ℝ) * ((mm d ν).choose l : ℝ) * lam d ^ (k + l) * C3) / C4 := by
    rw [le_div_iff₀ hC4pos, hC3, ← hm]; exact hw
  set c1 := ((mm d ν).choose k : ℝ)
  set c2 := ((mm d ν).choose l : ℝ)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc Real.exp (-38) * (F * Lam d ^ mm d ν)
      = F * (Lam d ^ mm d ν * Real.exp (-38)) := by ring
    _ ≤ F * (4374 * M * (c1 * c2 * lam d ^ (k + l) * C3) / C4) := by gcongr
    _ = 2074745664 * M * (c1 * (c2 / 4 * (lam d ^ (k + l) * (C3 * F / (118584 * C4))))) := by
        field_simp; ring
    _ ≤ 2074745664 * M * ∑ S ∈ powersetCard k (univ : Finset (Fin (mm d ν))),
        ∑ T ∈ powersetCard l (univ : Finset (Fin (mm d ν))),
          ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (by nlinarith) ?_
        refine Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun e _ => ?_
        unfold wt; split_ifs <;> positivity

set_option maxHeartbeats 1600000 in
/-- **The lower bound (W).** -/
theorem lowerAvg : LowerAvg := by
  refine ⟨Real.exp (-38) / (2074746 * 1000), by positivity, 8, fun d hd ν hν => ?_⟩
  set μ := 2 * ν with hμ
  set M := μ ^ 4 with hM
  have hμ16 : 16 ≤ μ := by omega
  have rμ : (16 : ℝ) ≤ μ := by exact_mod_cast hμ16
  have rM : (M : ℝ) = (μ : ℝ) ^ 4 := by rw [hM]; push_cast; ring
  have e43 : M = μ * μ ^ 3 := by rw [hM]; ring
  have e32 : μ ^ 3 = μ * μ ^ 2 := by ring
  have h3 : 16 * μ ^ 3 ≤ M := by rw [e43]; exact Nat.mul_le_mul_right _ hμ16
  have h2 : 16 * μ ^ 2 ≤ μ ^ 3 := by rw [e32]; exact Nat.mul_le_mul_right _ hμ16
  have h1 : 1 ≤ μ ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hM0 : (0 : ℝ) < M := by rw [rM]; positivity
  -- window indices
  let I := range (μ ^ 3) ×ˢ range (μ ^ 2)
  let kk : ℕ × ℕ → ℕ := fun x => M + μ ^ 3 + x.1
  let ll : ℕ × ℕ → ℕ := fun x => M - μ ^ 3 - x.1 + x.2
  have hI : ∀ x ∈ I, x.1 < μ ^ 3 ∧ x.2 < μ ^ 2 := by
    intro x hx
    have := Finset.mem_product.mp hx
    exact ⟨Finset.mem_range.mp this.1, Finset.mem_range.mp this.2⟩
  set A := fun (S T : Finset (Fin (mm d ν))) => ∑ e : Pairings d ν, wt (lam d) (pr e) S T with hA
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  have hA0 : ∀ S T, 0 ≤ A S T := by
    intro S T; refine Finset.sum_nonneg fun e _ => ?_
    unfold wt; split_ifs <;> positivity
  have hterm : ∀ x ∈ I, Real.exp (-38) * ((2 * hh d ν)! * Lam d ^ mm d ν) / (2074746 * 1000 * M) ≤
      ∑ S ∈ powersetCard (kk x) univ, ∑ T ∈ powersetCard (ll x) univ, A S T := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hI x hx
    rw [div_le_iff₀ (by positivity), mul_comm _ (2074746 * 1000 * (M : ℝ))]
    have k1 : ((kk x : ℕ) : ℝ) - M = μ ^ 3 + x.1 := by simp only [kk]; push_cast; ring
    have k2 : ((kk x : ℕ) : ℝ) + (ll x : ℕ) - 2 * M = x.2 := by
      have : kk x + ll x = 2 * M + x.2 := by simp only [kk, ll]; omega
      have h : ((kk x : ℕ) : ℝ) + (ll x : ℕ) = 2 * M + x.2 := by exact_mod_cast this
      rw [h]; ring
    refine pair_lower hd (M := M) rfl (by omega) (by simp only [kk]; omega)
      (by simp only [kk]; omega) (by simp only [ll]; omega) (by simp only [kk, ll]; omega) ?_ ?_
    · rw [k1, rM]
      have hx1' : (x.1 : ℝ) ≤ μ ^ 3 := by exact_mod_cast hx1.le
      have hμ0 : (0 : ℝ) < μ := by linarith
      have h5 : ((μ : ℝ) ^ 3 + x.1) / μ ^ 4 ≤ 2 / μ := by
        rw [div_le_div_iff₀ (by positivity) hμ0]; nlinarith
      calc (μ : ℝ) ^ 4 * (((μ : ℝ) ^ 3 + x.1) / μ ^ 4) ^ 4 ≤ (μ : ℝ) ^ 4 * (2 / μ) ^ 4 := by gcongr
        _ = 16 := by field_simp; norm_num
    · rw [k2, rM]
      have hx2' : (x.2 : ℝ) ≤ μ ^ 2 := by exact_mod_cast hx2.le
      have hμ0 : (0 : ℝ) < μ := by linarith
      calc (μ : ℝ) ^ 4 * ((x.2 : ℝ) / μ ^ 4) ^ 2 ≤ (μ : ℝ) ^ 4 * ((μ : ℝ) ^ 2 / μ ^ 4) ^ 2 := by gcongr
        _ = 1 := by field_simp
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
    nsmul_eq_mul] at hsum
  -- the windows are disjoint and contained in the event
  have hcover : ∑ x ∈ I, ∑ S ∈ powersetCard (kk x) univ, ∑ T ∈ powersetCard (ll x) univ, A S T ≤
      ∑ S, ∑ T, if T.card + μ ^ 3 ≤ S.card then A S T else 0 := by
    have e1 : ∀ x ∈ I, ∑ S ∈ powersetCard (kk x) univ, ∑ T ∈ powersetCard (ll x) univ, A S T
        = ∑ p : Finset (Fin (mm d ν)) × Finset (Fin (mm d ν)),
            if p.1.card = kk x ∧ p.2.card = ll x then A p.1 p.2 else 0 := by
      intro x _
      rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not univ
        (fun S : Finset (Fin (mm d ν)) => S.card = kk x)]
      rw [Finset.sum_eq_zero (s := univ.filter fun S : Finset (Fin (mm d ν)) => ¬S.card = kk x), add_zero]
      · refine Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard]) fun S hS => ?_
        have hS' := (Finset.mem_filter.mp hS).2
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext T; simp [Finset.mem_powersetCard, hS']) fun _ _ => rfl
      · intro S hS
        have hS' := (Finset.mem_filter.mp hS).2
        exact Finset.sum_eq_zero fun T _ => ite_eq_right fun h => hS' h.1
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, ← Fintype.sum_prod_type'
      (f := fun S T : Finset (Fin (mm d ν)) => if T.card + μ ^ 3 ≤ S.card then A S T else 0)]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hex : ∃ x ∈ I, p.1.card = kk x ∧ p.2.card = ll x
    · obtain ⟨x, hx, hx1, hx2⟩ := hex
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left ⟨hx1, hx2⟩, ite_eq_left]
        obtain ⟨y1, y2⟩ := hI x hx
        rw [hx1, hx2]; simp only [kk, ll]; omega
      · intro y hy hyx
        refine ite_eq_right fun h => hyx ?_
        obtain ⟨y1, y2⟩ := hI x hx
        obtain ⟨z1, z2⟩ := hI y hy
        have a1 : kk x = kk y := hx1.symm.trans h.1
        have a2 : ll x = ll y := hx2.symm.trans h.2
        simp only [kk, ll] at a1 a2
        exact Prod.ext (by omega) (by omega)
      · exact fun h => absurd hx h
    · push Not at hex
      rw [Finset.sum_eq_zero fun x hx => ite_eq_right fun h => hex x hx h.1 h.2]
      split_ifs
      · exact hA0 _ _
      · exact le_rfl
  have hswap : ∑ S : Finset (Fin (mm d ν)), ∑ T, (if T.card + μ ^ 3 ≤ S.card then A S T else 0) =
      ∑ e : Pairings d ν, ∑ S, ∑ T,
        if T.card + (2 * ν) ^ 3 ≤ S.card then wt (lam d) (pr e) S T else 0 := by
    rw [Finset.sum_comm (s := (univ : Finset (Pairings d ν)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm (s := (univ : Finset (Pairings d ν)))]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs
    · rfl
    · simp
  rw [← hswap]
  refine le_trans ?_ (hsum.trans hcover)
  have hνμ : (ν : ℝ) ≤ μ := by rw [hμ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hF0 : (0 : ℝ) ≤ ((2 * hh d ν)! : ℝ) := Nat.cast_nonneg _
  calc Real.exp (-38) / (2074746 * 1000) * ((2 * hh d ν)! * (ν * Lam d ^ mm d ν))
      ≤ Real.exp (-38) / (2074746 * 1000) * ((2 * hh d ν)! * (μ * Lam d ^ mm d ν)) := by gcongr
    _ = _ := by rw [rM]; push_cast; field_simp

end CriticalMixing.HCLower
