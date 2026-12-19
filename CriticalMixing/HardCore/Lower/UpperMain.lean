import CriticalMixing.HardCore.Lower.UpperSum
import CriticalMixing.HardCore.Lower.RowSum

/-!
# The upper bound (U), conditional on the one-variable inequality

`OneVarAt c` is an explicit hypothesis of `row_bound`, `row_zero` and `upperAvg_of`.
-/

noncomputable section

open Finset

open scoped Classical Nat

namespace CriticalMixing.HCLower

variable {d ν : ℕ} {c : ℝ}

/-- The contribution of sets `S` of size more than `100 M`, for a fixed pairing. -/
lemma tail_bound (hd : 2 ≤ d) {M m D : ℕ} (hm : m = (d + 1) * M) (om : Equiv.Perm (Fin m × Fin D)) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 100 * M < S.card), ∑ T, wt (lam d) om S T ≤ 1 := by
  have hlam := lam_pos hd
  have hl24 := lam_mul_le hd
  set a := lam d with ha
  have he : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
  have h1 : ∀ S ∈ univ.filter (fun S : Finset (Fin m) => 100 * M < S.card), ∑ T, wt a om S T ≤
      Real.exp (-(100 * M : ℝ)) * (1 + a) ^ m * ((Real.exp 1 * a) ^ S.card * 1 ^ (m - S.card)) := by
    intro S hS
    have hS' : 100 * M < S.card := (Finset.mem_filter.mp hS).2
    refine (wt_sum_le hlam om S).trans ?_
    have h2 : (1 : ℝ) ≤ Real.exp (-(100 * M : ℝ)) * Real.exp 1 ^ S.card := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, mul_one]
      apply Real.one_le_exp
      have : (100 * M : ℝ) ≤ S.card := by exact_mod_cast hS'.le
      linarith
    calc a ^ S.card * (1 + a) ^ m = 1 * (a ^ S.card * (1 + a) ^ m) := by ring
      _ ≤ Real.exp (-(100 * M : ℝ)) * Real.exp 1 ^ S.card * (a ^ S.card * (1 + a) ^ m) := by gcongr
      _ = _ := by rw [one_pow, mul_one, mul_pow]; ring
  have h3 : ∑ S : Finset (Fin m), (Real.exp 1 * a) ^ S.card * 1 ^ (m - S.card) = (Real.exp 1 * a + 1) ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow (Real.exp 1 * a) 1 (univ : Finset (Fin m))
    simpa [Finset.powerset_univ] using this
  calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 100 * M < S.card),
        Real.exp (-(100 * M : ℝ)) * (1 + a) ^ m * ((Real.exp 1 * a) ^ S.card * 1 ^ (m - S.card)) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ S : Finset (Fin m),
        Real.exp (-(100 * M : ℝ)) * (1 + a) ^ m * ((Real.exp 1 * a) ^ S.card * 1 ^ (m - S.card)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.exp (-(100 * M : ℝ)) * (1 + a) ^ m * (Real.exp 1 * a + 1) ^ m := by
        rw [← Finset.mul_sum, h3]
    _ ≤ Real.exp (-(100 * M : ℝ)) * Real.exp a ^ m * Real.exp (Real.exp 1 * a) ^ m := by
        have e1 : 1 + a ≤ Real.exp a := by have := Real.add_one_le_exp a; linarith
        have e2 := Real.add_one_le_exp (Real.exp 1 * a)
        gcongr
    _ = Real.exp (-(100 * M : ℝ) + m * a + m * (Real.exp 1 * a)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    _ ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        have e3 : (m : ℝ) * a = (a * (d + 1)) * M := by rw [hm]; push_cast; ring
        have e4 : (m : ℝ) * a ≤ 24 * M := by rw [e3]; gcongr
        have e5 : (0 : ℝ) ≤ m * a := by positivity
        have e6 : (m : ℝ) * (Real.exp 1 * a) ≤ 2.72 * (24 * M) := by
          calc (m : ℝ) * (Real.exp 1 * a) = Real.exp 1 * (m * a) := by ring
            _ ≤ 2.72 * (24 * M) := by gcongr
        norm_num at e6 ⊢
        linarith

/-- The sum over `k` of the quartic weights. -/
lemma sum_quartic {t w : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : 1 ≤ w) (M : ℝ) (N : ℕ) :
    ∑ k ∈ range N, Real.exp (-(t * (|(k : ℝ) - M| / w) ^ 4)) ≤ 12 / t * w := by
  have hw0 : 0 < w := by linarith
  have h1 : ∀ k ∈ range N, Real.exp (-(t * (|(k : ℝ) - M| / w) ^ 4)) ≤
      3 * Real.exp (-(t / w * |(k : ℝ) - M|)) := by
    intro k _
    have h2 := quartic_linear (s := |(k : ℝ) - M| / w) (by positivity)
    have h3 : -(t * (|(k : ℝ) - M| / w) ^ 4) ≤ 1 + -(t / w * |(k : ℝ) - M|) := by
      have h4 := mul_le_mul_of_nonneg_left h2 ht.le
      have h5 : t * (|(k : ℝ) - M| / w) = t / w * |(k : ℝ) - M| := by ring
      linarith
    calc _ ≤ Real.exp (1 + -(t / w * |(k : ℝ) - M|)) := Real.exp_le_exp.mpr h3
      _ = Real.exp 1 * Real.exp (-(t / w * |(k : ℝ) - M|)) := Real.exp_add _ _
      _ ≤ _ := by
          have := Real.exp_one_lt_d9
          gcongr; linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h6 := two_sided (t := t / w) (by positivity) M N
  have h7 : 1 / (t / w) = w / t := by field_simp
  rw [h7] at h6
  have h8 : 1 ≤ w / t := by rw [le_div_iff₀ ht]; linarith
  have h9 : 12 / t * w = 3 * (2 * (w / t + w / t)) := by ring
  rw [h9]; linarith

/-- The constant of `row_le`. -/
def K7 : ℝ := 2484432000000

/-- **One row of the sum**, near and far from the critical count. -/
lemma row_bound (hd : 2 ≤ d) (hc : 0 < c) (hc1 : c ≤ 1) (H : OneVarAt c) {μ M m h k : ℕ}
    (hμ : 1 ≤ μ) (hM : M = μ ^ 4) (hm : m = (d + 1) * M) (hh : m * (d + 1) = 2 * h)
    (hk : 1 ≤ k) (hk2 : 2 * k ≤ m) (hk100 : k ≤ 100 * M) :
    row d m h k ≤ Lam d ^ m * (K7 * 1751040 / (μ : ℝ) ^ 2 *
        Real.exp (-(c / 10000000 * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4))
      + K7 * 120 * (μ : ℝ) ^ 2 * Real.exp (-(c / 10000000 * M / 16))) := by
  have hLam := Lam_pos hd
  have rμ : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have rμ0 : (0 : ℝ) < μ := by linarith
  have rM : (M : ℝ) = ((μ : ℝ) ^ 2) ^ 2 := by rw [hM]; push_cast; ring
  have hS : 1 ≤ (μ : ℝ) ^ 2 := one_le_pow₀ rμ
  have rM0 : (0 : ℝ) < M := by rw [rM]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_pow _ _ (by omega)
  have P : ∀ j ∈ range (k * (d + 1) / 2 + 1), Par d M m h k j := fun j hj =>
    ⟨hd, hM1, hm, hh, hk, hk2, by rw [Finset.mem_range] at hj; omega⟩
  have hK : (0 : ℝ) < K7 := by unfold K7; norm_num
  have rk1 : (1 : ℝ) ≤ √((k : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  by_cases hnear : M ≤ 2 * k ∧ 2 * k ≤ 3 * M
  · have h1 := row_le (B := 875520 / (μ : ℝ) ^ 2) hS rM hc hc1 H hk100 (by positivity) P
      fun j hj => preA_near (P j hj) hS rM hnear.1 hnear.2
    have r1 : (M : ℝ) ≤ 2 * k := by exact_mod_cast hnear.1
    have r2 : 2 * (k : ℝ) ≤ 3 * M := by exact_mod_cast hnear.2
    have h2 : (μ : ℝ) ^ 2 / 2 ≤ √((k : ℝ) + 1) := by
      apply Real.le_sqrt_of_sq_le
      rw [rM] at r1; nlinarith
    have h3 : 875520 / (μ : ℝ) ^ 2 * (μ : ℝ) ^ 2 / √((k : ℝ) + 1) ≤ 1751040 / (μ : ℝ) ^ 2 := by
      rw [div_mul_cancel₀ _ (by positivity)]
      calc (875520 : ℝ) / √((k : ℝ) + 1) ≤ 875520 / ((μ : ℝ) ^ 2 / 2) := by gcongr
        _ = _ := by field_simp; norm_num
    have hu : |(k : ℝ) / M - 1| ≤ 1 := by
      rw [abs_le]; constructor
      · have : 0 ≤ (k : ℝ) / M := by positivity
        linarith
      · have : (k : ℝ) / M ≤ 2 := by rw [div_le_iff₀ rM0]; linarith
        linarith
    have h4 : (M : ℝ) * min 1 (((k : ℝ) / M - 1) ^ 4) = (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4 := by
      have e1 : ((k : ℝ) / M - 1) ^ 4 = |(k : ℝ) / M - 1| ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      have e2 : |(k : ℝ) / M - 1| = |(k : ℝ) - M| / M := by
        rw [← abs_of_pos rM0, ← abs_div, abs_of_pos rM0]; congr 1; field_simp
      rw [e1, min_eq_right (pow_le_one₀ (abs_nonneg _) hu), e2, div_pow, div_pow, rM]
      field_simp
    rw [h4] at h1
    refine h1.trans ?_
    have h5 : 0 ≤ K7 * 120 * (μ : ℝ) ^ 2 * Real.exp (-(c / 10000000 * M / 16)) := by positivity
    calc 2484432000000 * (875520 / (μ : ℝ) ^ 2 * (μ : ℝ) ^ 2 / √((k : ℝ) + 1)) * (Lam d ^ m *
          Real.exp (-(c / 10000000 * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4)))
        ≤ 2484432000000 * (1751040 / (μ : ℝ) ^ 2) * (Lam d ^ m *
          Real.exp (-(c / 10000000 * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4))) := by gcongr
      _ = Lam d ^ m * (K7 * 1751040 / (μ : ℝ) ^ 2 *
          Real.exp (-(c / 10000000 * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4))) := by unfold K7; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 := row_le (B := 120) hS rM hc hc1 H hk100 (by norm_num) P fun j hj => by
      have e1 : Real.exp (-(Jn d h k j / 24)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr; have := (P j hj).J_nonneg'; linarith
      calc preA d k j * Real.exp (-(Jn d h k j / 24)) ≤ 120 * 1 := by
            gcongr
            · exact preA_le d k j
        _ = 120 := by norm_num
    have hmin : (1 : ℝ) / 16 ≤ min 1 (((k : ℝ) / M - 1) ^ 4) := by
      refine le_min (by norm_num) ?_
      have h2 : 1 / 2 ≤ |(k : ℝ) / M - 1| := by
        rcases not_and_or.mp hnear with h3 | h3
        · have h4 : 2 * (k : ℝ) ≤ M := by exact_mod_cast (not_le.mp h3).le
          have h5 : (k : ℝ) / M ≤ 1 / 2 := by rw [div_le_iff₀ rM0]; linarith
          have := neg_abs_le ((k : ℝ) / M - 1); linarith
        · have h4 : 3 * (M : ℝ) ≤ 2 * k := by exact_mod_cast (not_le.mp h3).le
          have h5 : 3 / 2 ≤ (k : ℝ) / M := by rw [le_div_iff₀ rM0]; linarith
          have := le_abs_self ((k : ℝ) / M - 1); linarith
      have e1 : ((k : ℝ) / M - 1) ^ 4 = |(k : ℝ) / M - 1| ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [e1]
      calc (1 : ℝ) / 16 = (1 / 2) ^ 4 := by norm_num
        _ ≤ _ := by gcongr
    refine h1.trans ?_
    have h5 : 0 ≤ K7 * 1751040 / (μ : ℝ) ^ 2 *
        Real.exp (-(c / 10000000 * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4)) := by positivity
    have h6 : Real.exp (-(c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4)))) ≤
        Real.exp (-(c / 10000000 * M / 16)) := by
      apply Real.exp_le_exp.mpr
      have : c / 10000000 * (M * (1 / 16)) ≤ c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4)) := by
        gcongr
      linarith
    have h7 : 120 * (μ : ℝ) ^ 2 / √((k : ℝ) + 1) ≤ 120 * (μ : ℝ) ^ 2 := div_le_self (by positivity) rk1
    calc 2484432000000 * (120 * (μ : ℝ) ^ 2 / √((k : ℝ) + 1)) * (Lam d ^ m *
          Real.exp (-(c / 10000000 * (M * min 1 (((k : ℝ) / M - 1) ^ 4)))))
        ≤ 2484432000000 * (120 * (μ : ℝ) ^ 2) * (Lam d ^ m * Real.exp (-(c / 10000000 * M / 16))) := by
          gcongr
      _ = Lam d ^ m * (K7 * 120 * (μ : ℝ) ^ 2 * Real.exp (-(c / 10000000 * M / 16))) := by
          unfold K7; ring
      _ ≤ _ := by gcongr; linarith

/-- The row of the empty set. -/
lemma row_zero (hd : 2 ≤ d) (hc : 0 ≤ c) (H : OneVarAt c) (m h : ℕ) : row d m h 0 ≤ Lam d ^ m := by
  have h1 : row d m h 0 = coef d m 0 := by
    have hF : ((2 * h)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    unfold row term
    simp [cntN, coef, div_self hF]
  rw [h1]
  have h2 := coef_crude hd hc H (q := m) (r := 0) (Nat.zero_le _)
  have e : mainT d m 0 = 0 := by unfold mainT; simp [ent_zero_left]
  rwa [e, Real.exp_zero, mul_one] at h2

lemma one_le_Lam (hd : 2 ≤ d) (hc : 0 ≤ c) (H : OneVarAt c) : 1 ≤ Lam d := by
  have h1 := H d hd 0 le_rfl
  have hlam := lam_pos hd
  have hLam := Lam_pos hd
  have e0 : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
  have e1 : (0 : ℝ) ^ (d + 1) = 0 := zero_pow (by omega)
  rw [e0, e1] at h1
  norm_num at h1
  have h2 : Real.exp (-(c / (d + 1))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; have : 0 ≤ c / ((d : ℝ) + 1) := by positivity
    linarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The upper bound (U)**, conditional on the one-variable inequality. -/
theorem upperAvg_of (hc : 0 < c) (hc1 : c ≤ 1) (H : OneVarAt c) : UpperAvg := by
  set t : ℝ := c / 10000000 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  have hK : (0 : ℝ) < K7 := by unfold K7; norm_num
  set C8 : ℝ := K7 * 1751040 * (12 / t) with hC8
  set C9 : ℝ := K7 * 120 * 101 * (512 / t ^ 2) with hC9
  refine ⟨2 + 4 * (1 + C8 + C9), by positivity, fun d hd ν hν => ?_⟩
  set μ := 2 * ν with hμ
  set M := μ ^ 4 with hM
  set m := mm d ν with hmdef
  set h := hh d ν with hhdef
  have hm : m = (d + 1) * M := rfl
  have hhm : m * (d + 1) = 2 * h := mm_mul d ν
  have hLam := Lam_pos hd
  have hlam := lam_pos hd
  have hLam1 := one_le_Lam hd hc.le H
  have rμ : (1 : ℝ) ≤ μ := by exact_mod_cast (by omega : 1 ≤ μ)
  have rμ0 : (0 : ℝ) < μ := by linarith
  have rM : (M : ℝ) = (μ : ℝ) ^ 4 := by rw [hM]; push_cast; ring
  have rM1 : (1 : ℝ) ≤ M := by rw [rM]; exact one_le_pow₀ rμ
  have hF0 : (0 : ℝ) < ((2 * h)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcardE : Fintype.card (Pairings d ν) = (2 * h)! := by
    rw [Fintype.card_equiv (Classical.arbitrary (Pairings d ν)), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  have hwt : ∀ (e : Pairings d ν) S T, 0 ≤ wt (lam d) (pr e) S T := fun e S T => by
    unfold wt; split_ifs <;> positivity
  -- the rows
  set I := (range (m + 1)).filter fun k => 2 * k ≤ m ∧ k ≤ 100 * M with hI
  have hrows : ∑ k ∈ I, row d m h k ≤ Lam d ^ m * ((1 + C8 + C9) * μ) := by
    set near : ℕ → ℝ := fun k => K7 * 1751040 / (μ : ℝ) ^ 2 *
      Real.exp (-(t * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4)) with hnear
    set far : ℝ := K7 * 120 * (μ : ℝ) ^ 2 * Real.exp (-(t * M / 16)) with hfar
    have hfar0 : 0 ≤ far := by positivity
    have hnear0 : ∀ k, 0 ≤ near k := fun k => by rw [hnear]; positivity
    have h1 : ∀ k ∈ I, row d m h k ≤
        (if k = 0 then Lam d ^ m else 0) + Lam d ^ m * (near k + far) := by
      intro k hk
      rw [hI, Finset.mem_filter] at hk
      have h0 : 0 ≤ Lam d ^ m * (near k + far) := by have := hnear0 k; positivity
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [ite_eq_left rfl]; have := row_zero hd hc.le H m h; linarith
      · rw [ite_eq_right hk0.ne', zero_add]
        exact row_bound hd hc hc1 H (by omega) hM hm hhm hk0 hk.2.1 hk.2.2
    have hsub : I ⊆ range (100 * M + 1) := by
      intro k hk; rw [hI, Finset.mem_filter] at hk; rw [Finset.mem_range]; omega
    have h2 : ∑ k ∈ I, near k ≤ C8 * μ := by
      calc ∑ k ∈ I, near k ≤ ∑ k ∈ range (100 * M + 1), near k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnear0 k
        _ = K7 * 1751040 / (μ : ℝ) ^ 2 * ∑ k ∈ range (100 * M + 1),
              Real.exp (-(t * (|(k : ℝ) - M| / (μ : ℝ) ^ 3) ^ 4)) := by rw [Finset.mul_sum]
        _ ≤ K7 * 1751040 / (μ : ℝ) ^ 2 * (12 / t * (μ : ℝ) ^ 3) := by
            gcongr
            exact sum_quartic ht0 ht1 (one_le_pow₀ rμ) M _
        _ = C8 * μ := by rw [hC8]; field_simp
    have h3 : ∑ _k ∈ I, far ≤ C9 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : (I.card : ℝ) ≤ 101 * M := by
        have h5 := Finset.card_le_card hsub
        rw [Finset.card_range] at h5
        have h6 : (I.card : ℝ) ≤ 100 * M + 1 := by exact_mod_cast h5
        linarith
      have h7 := sq_mul_exp_neg (x := t * M / 16) (by positivity)
      have h8 : (μ : ℝ) ^ 2 ≤ M := by rw [rM]; exact pow_le_pow_right₀ rμ (by norm_num)
      calc (I.card : ℝ) * far ≤ 101 * M * (K7 * 120 * M * Real.exp (-(t * M / 16))) := by
            rw [hfar]; gcongr
        _ = K7 * 120 * 101 * (256 / t ^ 2) *
              ((t * M / 16) ^ 2 * Real.exp (-(t * M / 16))) := by field_simp; norm_num
        _ ≤ K7 * 120 * 101 * (256 / t ^ 2) * 2 := by gcongr
        _ = C9 := by rw [hC9]; ring
    have h9 : ∑ k ∈ I, (if k = 0 then Lam d ^ m else 0) ≤ Lam d ^ m := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · positivity
    have hC80 : 0 < C8 := by positivity
    have hC90 : 0 < C9 := by positivity
    have hLm : 0 < Lam d ^ m := by positivity
    calc ∑ k ∈ I, row d m h k
        ≤ ∑ k ∈ I, ((if k = 0 then Lam d ^ m else 0) + Lam d ^ m * (near k + far)) :=
          Finset.sum_le_sum h1
      _ = ∑ k ∈ I, (if k = 0 then Lam d ^ m else 0) +
            Lam d ^ m * (∑ k ∈ I, near k + ∑ _k ∈ I, far) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Lam d ^ m + Lam d ^ m * (C8 * μ + C9) := by gcongr
      _ = Lam d ^ m * (1 + C8 * μ + C9) := by ring
      _ ≤ Lam d ^ m * ((1 + C8 + C9) * μ) := by
          gcongr; nlinarith
  -- sets of size at most `100 M`
  have hA : ∑ S ∈ (univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m)).filter
      (fun S => S.card ≤ 100 * M), ∑ T, ∑ e : Pairings d ν, wt (lam d) (pr e) S T
      ≤ ((2 * h)! : ℝ) * (Lam d ^ m * ((1 + C8 + C9) * μ)) := by
    set g : ℕ → ℝ := fun k => lam d ^ k * ∑ j ∈ range (k * (d + 1) / 2 + 1),
      (cntN h j (k * (d + 1) - 2 * j) : ℝ) *
        (coef d k (2 * j) * coef d (m - k) (k * (d + 1) - 2 * j)) with hg
    have h1 : ∀ k, (m.choose k : ℝ) * g k = ((2 * h)! : ℝ) * row d m h k := by
      intro k
      have gen : ∀ a b n x F : ℝ, F ≠ 0 → a * (b * (n * x)) = F * (a * b * (n / F) * x) := by
        intro a b n x F hF; field_simp
      simp only [hg]
      unfold row term
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => gen _ _ _ _ _ hF0.ne'
    have h2 : ∑ S ∈ (univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m)).filter
        (fun S => S.card ≤ 100 * M), ∑ T, ∑ e : Pairings d ν, wt (lam d) (pr e) S T
        = ∑ S : Finset (Fin m), if 2 * S.card ≤ m ∧ S.card ≤ 100 * M then g S.card else 0 := by
      rw [Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with hS
      · exact avg_S hhm S hS.1
      · rfl
    have h3 : ∑ S : Finset (Fin m), (if 2 * S.card ≤ m ∧ S.card ≤ 100 * M then g S.card else 0)
        = ∑ k ∈ range (m + 1), (m.choose k : ℝ) *
            (if 2 * k ≤ m ∧ k ≤ 100 * M then g k else 0) := by
      have := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin m)))
        (fun k => if 2 * k ≤ m ∧ k ≤ 100 * M then g k else 0)
      rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
      rw [this]
      exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
    have h4 : ∑ k ∈ range (m + 1), (m.choose k : ℝ) *
        (if 2 * k ≤ m ∧ k ≤ 100 * M then g k else 0) = ((2 * h)! : ℝ) * ∑ k ∈ I, row d m h k := by
      rw [hI, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · exact h1 k
      · simp
    rw [h2, h3, h4]
    gcongr
  -- larger sets
  have hB : ∑ S ∈ (univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m)).filter
      (fun S => ¬S.card ≤ 100 * M), ∑ T, ∑ e : Pairings d ν, wt (lam d) (pr e) S T
      ≤ ((2 * h)! : ℝ) := by
    have h1 : ∀ S, ∑ T, ∑ e : Pairings d ν, wt (lam d) (pr e) S T
        = ∑ e : Pairings d ν, ∑ T, wt (lam d) (pr e) S T := fun S => Finset.sum_comm
    rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
    calc _ ≤ ∑ _e : Pairings d ν, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          refine le_trans ?_ (tail_bound hd hm (pr e))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ =>
            Finset.sum_nonneg fun T _ => hwt e S T
          intro S hS
          rw [Finset.mem_filter] at hS
          exact Finset.mem_filter.mpr ⟨mem_univ _, not_le.mp hS.2⟩
      _ = ((2 * h)! : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, hcardE, nsmul_eq_mul, mul_one]
  -- assemble
  have hswap : ∑ e : Pairings d ν, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m),
      ∑ T, wt (lam d) (pr e) S T =
      ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m), ∑ T,
        ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
  have hLm1 : 1 ≤ Lam d ^ m := one_le_pow₀ hLam1
  have rν : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have rμν : (μ : ℝ) = 2 * ν := by rw [hμ]; push_cast; ring
  calc ∑ e : Pairings d ν, ∑ S, ∑ T, wt (lam d) (pr e) S T
      ≤ ∑ e : Pairings d ν, 2 * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m),
          ∑ T, wt (lam d) (pr e) S T :=
        Finset.sum_le_sum fun e _ => half_bound (by omega) hlam (pr_invol e)
    _ = 2 * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m), ∑ T,
          ∑ e : Pairings d ν, wt (lam d) (pr e) S T := by rw [← Finset.mul_sum, hswap]
    _ ≤ 2 * (((2 * h)! : ℝ) * (Lam d ^ m * ((1 + C8 + C9) * μ)) + ((2 * h)! : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (univ.filter (fun S : Finset (Fin m) => 2 * S.card ≤ m)) (fun S => S.card ≤ 100 * M)]
        gcongr
    _ ≤ (2 + 4 * (1 + C8 + C9)) * (((2 * h)! : ℝ) * (ν * Lam d ^ m)) := by
        have h1 : ((2 * h)! : ℝ) * 1 ≤ ((2 * h)! : ℝ) * (ν * Lam d ^ m) := by
          gcongr; nlinarith
        rw [rμν]; linarith

end CriticalMixing.HCLower
