import CriticalMixing.Ising.Upper.Influence.Deviation
import CriticalMixing.Ising.Upper.Influence.Scales
import CriticalMixing.Ising.Upper.Influence.Model
import CriticalMixing.Shared.Moment

/-!
# Influence after pinning (Lemma 2.3, estimate (2.10))

A site `u` is exceptional for the pinned set `S` if `u ∉ S` and `Y0 > 1 + (126 + 68 C) ε` or `Y1 > ε`, where
`ε = ρ ^ (1 / 14)` and `C` is the constant of `Shared.PathSquare`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {ε ρ C : ℝ} {N D L : ℕ} {u : V}

/-- A node is bad if it is heavy or, when side branches are used, if it has too many missing children below it. -/
def BadN (G : SimpleGraph V) (d N D L : ℕ) (h η : ℝ) (u : V) (y : List V) : Prop :=
  Heavy G d N h u y ∨ (1 ≤ L ∧ η < acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) y)

/-- The nodes that are not bad are clean and respond to one pin. -/
theorem good_path (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hs : Scale d ε ρ N D L) {h : ℝ} {m : ℕ}
    {x : List V} (hx : x ∈ desc G m [u]) :
    Good G d (16 * ρ) D L (28 * ε ^ 2) (BadN G d N D L h (ε ^ 3 / 16) u) x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have h0 := hs.eps_pos
  have hρ0 : 0 ≤ ρ := by rw [hs.rho_eq]; positivity
  have hn := isNode_of_mem_level hx
  have hnb : ∀ i, 1 ≤ L → ¬BadN G d N D L h (ε ^ 3 / 16) u (pre x i) →
      acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) (pre x i) ≤ ε ^ 3 / 16 := fun i hL hB =>
    not_lt.1 fun h' => hB (Or.inr ⟨hL, h'⟩)
  have hsmall : ε ^ 3 / 16 ≤ ε ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_right hs.eps_le (sq_nonneg ε)]
  have hclean : ∀ i ∈ Icc 1 (x.length - 1), ¬BadN G d N D L h (ε ^ 3 / 16) u (pre x i) →
      Clean d G (2 * L) (pre x i) := by
    intro i hi hB
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    rcases Nat.eq_zero_or_pos L with hL | hL
    · rw [hL]; trivial
    · refine clean_of_acc hd hG (2 * L) (2 * (D + 1)) _ (hn.pre (by omega))
        (by rw [length_pre (by omega)]; omega) (by have := hs.L_le_D; omega)
        ((hnb i hL hB).trans_lt ?_)
      have h2 : ε ≤ ((d : ℝ)⁻¹) ^ L := by
        rw [inv_pow, ← one_div, le_one_div h0 (by positivity)]; exact hs.pow_le
      have h3 : ε ^ 2 ≤ ((d : ℝ)⁻¹) ^ (2 * L) := by
        rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ h0.le h2 2
      have h4 : 0 < ε ^ 2 := by positivity
      linarith
  refine ⟨hn, hclean, fun i hi hB l z t h1 hl hy => ?_⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have hlen : 2 ≤ (pre x i).length := by rw [length_pre (by omega)]; omega
    have hnode := hn.pre (by omega : i < x.length)
    have h2 := Gf_single (r := 16 * ρ) hd hG (by positivity) h1
      (by have := hs.L_le_D; omega : l ≤ D) hnode hlen ((hclean i hi hB).mono (by omega)) hy (e := 6 * ε ^ 2) (by positivity)
      (by have := hs.D_ge; nlinarith)
    refine h2.trans (add_le_add le_rfl ?_)
    have h3 := hnb i (by omega) hB
    have hacc : ∀ k, k ≤ 2 * (D + 1) →
        acc G (d : ℝ)⁻¹ k (defi d G) (pre x i) ≤ ε ^ 3 / 16 := by
      intro k hk
      refine (acc_le_acc hb0.le hk ?_).trans h3
      intro j y hmem
      exact defi_nonneg hG (isNode_of_mem_desc hnode hmem)
        (by rw [(suffix_of_mem_desc hmem).2]; omega)
    have h4 := acc_defi_nonneg hG (D + 1) hnode hlen
    have h5 : Real.artanh (d : ℝ)⁻¹ ≤ 1 := (artanh_le_two_mul hb0.le hb).trans (by linarith)
    have h6 := mul_le_mul h5 ((hacc (D + 1) (by omega)).trans hsmall) h4 zero_le_one
    have h7 := hs.field_le
    have h8 : (d : ℝ) ^ l ≤ 1 / ε :=
      (pow_le_pow_right₀ (by linarith) hl).trans hs.pow_le
    have h9 : 4 * (d : ℝ) ^ l * acc G (d : ℝ)⁻¹ (l + D + 1) (defi d G) (pre x i) ≤
        ε ^ 2 / 4 := by
      calc _ ≤ 4 * (1 / ε) * (ε ^ 3 / 16) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h8 (by norm_num))
              (hacc _ (by have := hs.L_le_D; omega)) (acc_defi_nonneg hG _ hnode hlen) (by positivity)
        _ = _ := by field_simp; ring
    linarith

/-- The total weight of the bad nodes. -/
theorem sum_bad_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hs : Scale d ε ρ N D L) (hC : 0 ≤ C)
    (hQ : ∑ v, Shared.pathWeight G d N u v ^ 2 ≤ C * (1 + Real.log (N + 1))) :
    ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l *
      ∑ x ∈ desc G l [u], (if BadN G d N D L (ε ^ 8) (ε ^ 3 / 16) u x then 1 else 0) ≤
        (17 * C + 8) / ε ^ 9 := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have h0 := hs.eps_pos
  have hη : 0 < ε ^ 3 / 16 := by positivity
  set q : ℝ := if 1 ≤ L then 1 else 0 with hq
  have hq0 : 0 ≤ q := by rw [hq]; split_ifs <;> norm_num
  have h1 : ∀ l ∈ Icc 1 N, ∀ x ∈ desc G l [u],
      (if BadN G d N D L (ε ^ 8) (ε ^ 3 / 16) u x then (1 : ℝ) else 0) ≤
        (if Heavy G d N (ε ^ 8) u x then 1 else 0) +
          q / (ε ^ 3 / 16) * acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) x := by
    intro l hl x hx
    have h2 := acc_defi_nonneg hG (2 * (D + 1)) (isNode_of_mem_level hx)
      (by rw [length_of_mem_level hx]; have := (Finset.mem_Icc.1 hl).1; omega)
    have h3 : 0 ≤ q / (ε ^ 3 / 16) * acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) x := by positivity
    have h4 : (0 : ℝ) ≤ if Heavy G d N (ε ^ 8) u x then 1 else 0 := by split_ifs <;> norm_num
    by_cases hB : BadN G d N D L (ε ^ 8) (ε ^ 3 / 16) u x
    · rw [ite_eq_left hB]
      rcases hB with hB | ⟨hL, hB⟩
      · rw [ite_eq_left hB]; linarith
      · have h5 : 1 ≤ q / (ε ^ 3 / 16) * acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) x := by
          rw [hq, ite_eq_left hL, one_div, inv_mul_eq_div, le_div_iff₀ hη]; linarith
        linarith
    · rw [ite_eq_right hB]; linarith
  have h2 : ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
      (if Heavy G d N (ε ^ 8) u x then (1 : ℝ) else 0) ≤ C * (1 + Real.log (N + 1)) / ε ^ 8 := by
    have h3 : ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
        (if Heavy G d N (ε ^ 8) u x then (1 : ℝ) else 0) ≤
        ∑ l ∈ range (N + 1), ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
          (if Heavy G d N (ε ^ 8) u x then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num)
      have := Finset.mem_Icc.1 hl
      exact Finset.mem_range.2 (by omega)
    refine h3.trans ?_
    rw [sum_levels_head u N (fun v => if ε ^ 8 < Shared.pathWeight G d N v u then 1 else 0) _
      fun a l => rfl]
    refine le_trans (le_of_eq ?_) (Shared.sum_large_le hQ (by positivity : 0 < ε ^ 8))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Shared.pathWeight_comm G d N v u]
    split_ifs <;> simp
  have h3 := sum_acc_defi_le (by omega : 1 ≤ d) hG u (2 * (D + 1)) N
  have h4 : ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
      (if BadN G d N D L (ε ^ 8) (ε ^ 3 / 16) u x then (1 : ℝ) else 0) ≤
      C * (1 + Real.log (N + 1)) / ε ^ 8 + q / (ε ^ 3 / 16) * ((2 * (D + 1)) * (d + 1)) := by
    calc _ ≤ ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
          ((if Heavy G d N (ε ^ 8) u x then (1 : ℝ) else 0) +
            q / (ε ^ 3 / 16) * acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) x) :=
          Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x hx => h1 l hl x hx) (by positivity)
      _ = ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
            (if Heavy G d N (ε ^ 8) u x then (1 : ℝ) else 0) +
          q / (ε ^ 3 / 16) * ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u],
            acc G (d : ℝ)⁻¹ (2 * (D + 1)) (defi d G) x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ _ := by
          refine add_le_add h2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
          push_cast at h3; exact h3
  refine h4.trans ?_
  rcases Nat.eq_zero_or_pos L with hL | hL
  · have h5 : q = 0 := by rw [hq, ite_eq_right (by omega)]
    rw [h5, zero_div, zero_mul, add_zero]
    have h6 : C * (1 + Real.log (N + 1)) / ε ^ 8 ≤ C * (17 / ε) / ε ^ 8 := by
      gcongr; exact hs.log_le
    have h7 : C * (17 / ε) / ε ^ 8 = 17 * C / ε ^ 9 := by field_simp
    have h8 : 17 * C / ε ^ 9 ≤ (17 * C + 8) / ε ^ 9 := by gcongr; linarith
    linarith
  · have h5 : q = 1 := by rw [hq, ite_eq_left (show 1 ≤ L from hL)]
    have h6 : (d : ℝ) ≤ 1 / ε := by
      refine le_trans ?_ hs.pow_le
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ L := pow_le_pow_right₀ (by linarith) hL
    refine le_trans (le_of_eq ?_) (hs.bad_le hC h6)
    rw [h5]; ring

/-- The exceptional pinned sets for the root `u`. -/
def Exc (G : SimpleGraph V) (d : ℕ) (ε ρ C : ℝ) (N D : ℕ) (u : V) (S : Finset V) : Prop :=
  1 + (126 + 68 * C) * ε ≤ Y0 G d (16 * ρ) D (Heavy G d N (ε ^ 8) u) ρ N u S ∨
    ε < Y1 G d (16 * ρ) D ρ N u S

/-- **The exceptional probability.** -/
theorem prob_exc_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hs : Scale d ε ρ N D L) (hC : 0 < C)
    (hQ : ∑ v, Shared.pathWeight G d N u v ^ 2 ≤ C * (1 + Real.log (N + 1))) :
    coinE ρ univ (fun S => if Exc G d ε ρ C N D u S then 1 else 0) ≤
      Real.exp (-(1 / (1 + 557056 * C) / 2 / ε)) + 2 * Real.exp (-(1 / ε)) / ε := by
  have h0 := hs.eps_pos
  have hε := hs.eps_le
  have hρ0 : 0 < ρ := by rw [hs.rho_eq]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hs.rho_eq]; exact pow_le_one₀ h0.le (by linarith)
  set κ : ℝ := 1 / (1 + 557056 * C) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκ2 : κ * (557056 * C) ≤ 1 := by
    rw [hκ, one_div, inv_mul_eq_div, div_le_one (by positivity)]; linarith
  set Hv := Heavy G d N (ε ^ 8) u with hHv
  set f := Y0 G d (16 * ρ) D Hv ρ N u with hf
  -- the mean
  have hmean : coinE ρ univ f ≤ 1 + (125 + 68 * C) * ε :=
    (root_mean hd hG hρ0 hρ1 (by have := hs.L_le_D; omega) (by positivity) (fun y hy => Or.inl hy)
      (fun m x hx => good_path hd hG hs hx) (sum_bad_le hd hG hs hC.le hQ)).trans
      (hs.mean_le hd hC.le (alph_nonneg hd L) (alph_ge hd L) le_rfl)
  -- the deviation of the main part
  have hQ' : C * (1 + Real.log (N + 1)) ≤ C * (17 / ε) := mul_le_mul_of_nonneg_left hs.log_le hC.le
  obtain ⟨e1, e2⟩ := hs.exponent hC.le hκ0 hκ1 hκ2 hQ'
  have hdev := coin_upper_exp (u := ρ) (s := κ / ε ^ 2) (r := ε) (a := sens G d N D (ε ^ 8) ρ u)
    (A := univ) (f := f) hρ0.le hρ1 (by positivity)
    (fun z _ => (mul_le_mul_of_nonneg_left (sens_le hd hG hρ0.le (by positivity) z)
      (by positivity)).trans e1) fun z _ S _ => Y0_sens hd hG hρ0.le z S
  have hdev2 : coinE ρ univ (fun S => if coinE ρ univ f + ε ≤ f S then 1 else 0) ≤
      Real.exp (-(κ / 2 / ε)) := by
    refine hdev.trans (Real.exp_le_exp.2 (le_trans ?_ e2))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_sens_sq_le hd hG hQ) (by positivity))
  -- the long paths
  have hlong : coinE ρ univ (fun S => if ε < Y1 G d (16 * ρ) D ρ N u S then 1 else 0) ≤
      2 * Real.exp (-(1 / ε)) / ε := by
    refine (markov hρ0.le hρ1 (fun S => Y1_nonneg hd hρ0.le S) h0).trans ?_
    refine div_le_div_of_nonneg_right ((Y1_mean hd hG hρ0 hρ1).trans ?_) h0.le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h2 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
    refine (pow_le_pow_left₀ (by linarith) h2 (N + 1)).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have := hs.N_ge
    push_cast; linarith
  refine le_trans ?_ (add_le_add hdev2 hlong)
  rw [← coinE_add]
  refine coinE_mono hρ0.le hρ1 fun S _ => ?_
  by_cases hE : Exc G d ε ρ C N D u S
  · rw [ite_eq_left hE]
    rcases hE with hE | hE
    · rw [ite_eq_left (show coinE ρ univ f + ε ≤ f S by rw [hf]; linarith)]
      split_ifs <;> norm_num
    · rw [ite_eq_left hE]
      split_ifs <;> norm_num
  · rw [ite_eq_right hE]
    split_ifs <;> norm_num

/-- The bound outside the exceptional set. -/
theorem sum_paths_le (hd : 2 ≤ d) (hs : Scale d ε ρ N D L) {S : Finset V}
    (hE : ¬Exc G d ε ρ C N D u S) :
    ρ * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
      ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d (16 * ρ) D S (pre x i) ≤ 1 + (127 + 68 * C) * ε := by
  have hρ0 : 0 ≤ ρ := by rw [hs.rho_eq]; have := hs.eps_pos; positivity
  rw [Exc, not_or, not_le, not_lt] at hE
  set T : ℕ → ℝ := fun m => ((d : ℝ)⁻¹) ^ m *
    ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d (16 * ρ) D S (pre x i) with hT
  have hT0 : ∀ m, 0 ≤ T m := fun m => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => Gf_nonneg hd S _)
  have h1 : ∑ m ∈ range (Fintype.card V), T m ≤
      ∑ m ∈ range (N + 1), T m + ∑ m ∈ Ico (N + 1) (Fintype.card V), T m := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => hT0 m
    rw [Finset.mem_range] at hm
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have h2 : ρ * ∑ m ∈ range (N + 1), T m ≤ Y0 G d (16 * ρ) D (Heavy G d N (ε ^ 8) u) ρ N u S := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => Finset.prod_le_prod₀ (fun i _ => Gf_nonneg hd S _) fun i _ => ?_)
      (by positivity)) hρ0
    unfold gv; split_ifs
    · exact Gf_le_one hd S _
    · exact le_rfl
  have h3 : ρ * ∑ m ∈ Ico (N + 1) (Fintype.card V), T m = Y1 G d (16 * ρ) D ρ N u S := rfl
  have h4 := mul_le_mul_of_nonneg_left h1 hρ0
  rw [mul_add, h3] at h4
  linarith [hE.1, hE.2]

theorem bern_eq_coin (ρ : ℝ) (S : Finset V) : bern ρ S = coin ρ univ S := by
  unfold bern coin
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 3
  · ext v; simp
  · ext v; simp

end CriticalMixing.IsingUpper.Influence

namespace CriticalMixing.IsingUpper

open Influence in
/-- **Influence after pinning**, Lemma 2.3 at low densities (2.10), with exponent `1 / 14`. -/
theorem influenceAfterPinning [Interaction] : InfluenceAfterPinning := by
  intro M
  obtain ⟨C, hC, hPS⟩ := Shared.pathSquare
  obtain ⟨ε₀, hε0, hε1, hsmall⟩ := exists_small (κ := 1 / (1 + 557056 * C)) (by positivity) M
  have hθ : ε₀ ^ 14 ≤ 1 / 2 := by
    have : ε₀ ^ 14 ≤ ε₀ ^ 1 := pow_le_pow_of_le_one hε0.le (by linarith) (by norm_num)
    rw [pow_one] at this; linarith
  refine ⟨ε₀ ^ 14, 1 / 14, 127 + 68 * C, by positivity, hθ, by norm_num, by norm_num, by positivity, ?_⟩
  intro V _ inst G Δ hΔ hG ρ hρ0 hρθ
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  -- the scale
  set ε := ρ ^ (1 / 14 : ℝ) with hε
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hρ0 _
  have hερ : ε ^ 14 = ρ := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
  have hεle : ε ≤ ε₀ := by
    refine le_of_pow_le_pow_left₀ (n := 14) (by norm_num) hε0.le ?_
    rw [hερ]; exact hρθ
  obtain ⟨d, rfl⟩ : ∃ d, Δ = d + 1 := ⟨Δ - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  have hdeg : ∀ v, G.degree v ≤ d + 1 := fun v => (G.degree_le_maxDegree v).trans hG
  obtain ⟨N, D, L, hs⟩ := exists_scale hd hεpos (hεle.trans hε1)
  rw [hερ] at hs
  have hρ1 : ρ ≤ 1 := by linarith
  refine ⟨fun S => Sᶜ.filter fun u => Exc G d ε ρ C N D u S, fun S => Finset.filter_subset _ _,
    fun u => ?_, fun S u hu hB τ a ha => ?_⟩
  · -- the probability
    have h1 : ∑ S with u ∈ Sᶜ.filter (fun u => Exc G d ε ρ C N D u S), bern ρ S ≤
        coinE ρ univ (fun S => if Exc G d ε ρ C N D u S then 1 else 0) := by
      unfold coinE
      rw [Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_le_sum fun S _ => ?_
      have h2 := coin_nonneg hρ0.le hρ1 univ S
      rw [bern_eq_coin]
      beta_reduce
      by_cases hE : Exc G d ε ρ C N D u S
      · rw [ite_eq_left hE, mul_one]; split_ifs
        · exact le_rfl
        · exact h2
      · have h3 : u ∉ Sᶜ.filter (fun u => Exc G d ε ρ C N D u S) := fun h =>
          hE (Finset.mem_filter.1 h).2
        rw [ite_eq_right h3, ite_eq_right hE, mul_zero]
    refine h1.trans ((prob_exc_le hd hdeg hs hC (hPS V G d hd hdeg N u)).trans ?_)
    have h2 := hsmall ε hεpos hεle
    rwa [hερ] at h2
  · -- the influence
    have huS : u ∉ S := Finset.mem_compl.1 hu
    have hE : ¬Exc G d ε ρ C N D u S := fun h => hB (Finset.mem_filter.2 ⟨hu, h⟩)
    have h1 := influence_le hΔ rfl hG (τ := τ) huS ha D
    have h2 := sum_paths_le hd hs hE
    have hv : 0 ≤ svar (critLaw (d + 1) G S τ a) u := by
      rw [svar_eq critLaw_isLaw]
      have := (sq_le_one_iff_abs_le_one _).2 (abs_smean_le_one
        (critLaw_isLaw (Δ := d + 1) (G := G) (S := S) (τ := τ) (a := a)) u)
      linarith
    calc ρ * ∑ j, |scov (critLaw (d + 1) G S τ a) u j|
        ≤ ρ * (svar (critLaw (d + 1) G S τ a) u * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
          ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d (16 * ρ) D S (pre x i)) :=
          mul_le_mul_of_nonneg_left h1 hρ0.le
      _ = svar (critLaw (d + 1) G S τ a) u * (ρ * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
          ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d (16 * ρ) D S (pre x i)) := by ring
      _ ≤ svar (critLaw (d + 1) G S τ a) u * (1 + (127 + 68 * C) * ε) :=
          mul_le_mul_of_nonneg_left h2 hv
      _ = _ := by ring

end CriticalMixing.IsingUpper
