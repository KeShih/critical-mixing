import CriticalMixing.Ising.Upper.Influence.PathMean

/-!
# The mean at the root (end of Step 3)

`Y0` is `ρ` times the sum over all simple paths `x` from `u` with `m ≤ N` edges of `b ^ m ∏ G(pre x i)`, where the
factors at heavy nodes are omitted. `root_mean` sums the bound of `expected_product` over the paths.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

/-! ### Elementary sums -/

theorem geom_sum_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) : ∑ m ∈ Icc 1 N, q ^ m ≤ q / (1 - q) := by
  have h : ∀ N : ℕ, (∑ m ∈ Icc 1 N, q ^ m) * (1 - q) = q - q ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), h]
  linarith [pow_nonneg h0 (N + 1)]

theorem exp_sum_le {c : ℝ} (hc : 0 < c) (N : ℕ) : ∑ m ∈ Icc 1 N, Real.exp (-(c * m)) ≤ 1 / c := by
  have h1 : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h2 : ∀ m ∈ Icc 1 N, Real.exp (-(c * m)) = Real.exp (-c) ^ m := fun m _ => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Finset.sum_congr rfl h2]
  refine (geom_sum_le (Real.exp_pos _).le h1 N).trans ?_
  rw [div_le_div_iff₀ (by linarith) hc]
  have h3 := Real.add_one_le_exp c
  have h4 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-c)]

theorem moment_sum_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (N : ℕ) :
    ρ ^ 2 * ∑ m ∈ range (N + 1), (m : ℝ) * (1 - ρ) ^ m ≤ 1 := by
  have h : ∀ N : ℕ, ρ ^ 2 * ∑ m ∈ range (N + 1), (m : ℝ) * (1 - ρ) ^ m =
      (1 - ρ) - (1 - ρ) ^ (N + 1) * (1 + N * ρ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [h]
  have : 0 ≤ (1 - ρ) ^ (N + 1) * (1 + N * ρ) := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  linarith

theorem exp_neg_le_add {a b : ℝ} (ha : 0 ≤ a) {t : ℝ} (h : b - a ≤ t) (ht : 0 ≤ t) :
    Real.exp (-a) ≤ Real.exp (-b) + t := by
  rcases le_total b a with hab | hab
  · have : Real.exp (-a) ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
    linarith
  · have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := Real.exp_pos (-a)
    rw [h1]
    nlinarith

/-! ### The sum over the paths -/

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {r e ρ : ℝ} {D L N : ℕ}
  {Bad Hv : List V → Prop} {u : V}

/-- The main part of the influence at the root. -/
def Y0 (G : SimpleGraph V) (d : ℕ) (r : ℝ) (D : ℕ) (Hv : List V → Prop) (ρ : ℝ) (N : ℕ) (u : V)
    (S : Finset V) : ℝ :=
  ρ * ∑ m ∈ range (N + 1), ((d : ℝ)⁻¹) ^ m *
    ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, gv G d r D Hv S (pre x i)

theorem level_le' (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (u : V) (m : ℕ) :
    ((d : ℝ)⁻¹) ^ m * (desc G m [u]).card ≤ 1 + (d : ℝ)⁻¹ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [desc, Finset.card_singleton, pow_zero, Nat.cast_one, mul_one]
    have : 0 ≤ (d : ℝ)⁻¹ := by positivity
    linarith
  · refine (level_le hd hG u hm).trans (le_of_eq ?_)
    field_simp

/-- The bound for one path in the form that is summed. -/
theorem path_mean (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hLD : L ≤ D) (he : 0 ≤ e) (hHv : ∀ y, Hv y → Bad y) {m : ℕ} {x : List V} (hm : x ∈ desc G m [u])
    (hx : Good G d r D L e Bad x) :
    coinE ρ univ (fun S => ∏ i ∈ Icc 1 m, gv G d r D Hv S (pre x i)) ≤
      Real.exp (-(ρ * (1 + alph d L) * m)) + ρ * L +
        ρ * ((d + 2) ^ L + 1) * ∑ i ∈ Icc 1 m, (if Bad (pre x i) then 1 else 0) +
        m * (1 - ρ) ^ m * (2 * (d : ℝ) ^ L * (ρ * (e + 17 * ρ * (D + 1)))) := by
  have hl : x.length - 1 = m := by rw [length_of_mem_level hm]; omega
  have h := expected_product hd hG h0 h1 hLD he hx hHv u
  have hU := omitted_le (Bad := Bad) (L := L) hG hx.node
  rw [hl] at h hU
  set B := ∑ i ∈ Icc 1 m, (if Bad (pre x i) then (1 : ℝ) else 0) with hB
  set J : ℝ := ((ret G Bad L x).card : ℝ) with hJ
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hα0 := alph_nonneg hd L
  have hα1 := alph_le_one hd L
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hU0 : (0 : ℝ) ≤ L + (d + 2) ^ L * B := by positivity
  have hp : (1 - ρ) ^ m ≤ Real.exp (-(ρ * m)) := by
    have h2 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
    refine (pow_le_pow_left₀ (by linarith) h2 m).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : (1 - ρ) ^ m * Real.exp (-(ρ * (alph d L * J))) ≤
      Real.exp (-(ρ * (1 + alph d L) * m)) + ρ * (L + (d + 2) ^ L * B) := by
    refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← neg_add]
    refine exp_neg_le_add (by positivity) ?_ (by positivity)
    have h4 : alph d L * (m - J) ≤ 1 * (L + (d + 2) ^ L * B) :=
      (mul_le_mul_of_nonneg_left hU hα0).trans (mul_le_mul_of_nonneg_right hα1 hU0)
    have h5 := mul_le_mul_of_nonneg_left h4 h0
    nlinarith
  refine h.trans ?_
  rw [mul_add]
  nlinarith

/-- **The mean at the root.** `BW` bounds the total weight of the bad nodes up to depth `N`. -/
theorem root_mean (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hLD : L ≤ D) (he : 0 ≤ e) (hHv : ∀ y, Hv y → Bad y)
    (hx : ∀ m, ∀ x ∈ desc G m [u], Good G d r D L e Bad x) {BW : ℝ}
    (hBW : ∑ l ∈ Icc 1 N, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], (if Bad x then 1 else 0) ≤ BW) :
    coinE ρ univ (Y0 G d r D Hv ρ N u) ≤ ρ + (1 + (d : ℝ)⁻¹) / (1 + alph d L) +
      ρ ^ 2 * (N + 1) * ((1 + (d : ℝ)⁻¹) * L) + ρ ^ 2 * (N + 1) * ((d + 2) ^ L + 1) * BW +
      (1 + (d : ℝ)⁻¹) * (2 * (d : ℝ) ^ L * (e + 17 * ρ * (D + 1))) := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hα0 := alph_nonneg hd L
  set a := 1 + (d : ℝ)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  set A : ℕ → ℝ := fun m => ((d : ℝ)⁻¹) ^ m * (desc G m [u]).card with hA
  have hA0 : ∀ m, 0 ≤ A m := fun m => by positivity
  have hAa : ∀ m, A m ≤ a := fun m => level_le' (by omega) hG u m
  set E₁ := 2 * (d : ℝ) ^ L * (e + 17 * ρ * (D + 1)) with hE₁
  have hE0 : 0 ≤ E₁ := by positivity
  set nb : List V → ℕ → ℝ := fun x m => ∑ i ∈ Icc 1 m, (if Bad (pre x i) then 1 else 0) with hnb
  -- sum the bounds over one level
  have hlev : ∀ m, coinE ρ univ (fun S => ((d : ℝ)⁻¹) ^ m *
      ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, gv G d r D Hv S (pre x i)) ≤
      A m * Real.exp (-(ρ * (1 + alph d L) * m)) + A m * (ρ * L) +
        ρ * ((d + 2) ^ L + 1) * (((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u], nb x m) +
        A m * (m * (1 - ρ) ^ m * (ρ * E₁)) := by
    intro m
    rw [coinE_const_mul, coinE_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hm =>
      path_mean hd hG h0.le h1 hLD he hHv hm (hx m x hm)) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum (desc G m [u]) _ (ρ * (((d : ℝ) + 2) ^ L + 1))]
    simp only [Finset.sum_const, nsmul_eq_mul, hA, hE₁, hnb]
    ring
  have hY : coinE ρ univ (Y0 G d r D Hv ρ N u) = ρ * ∑ m ∈ range (N + 1),
      coinE ρ univ (fun S => ((d : ℝ)⁻¹) ^ m *
        ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, gv G d r D Hv S (pre x i)) := by
    rw [← coinE_sum, ← coinE_const_mul]; rfl
  rw [hY]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hlev m) h0.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the four sums
  have s1 : ∑ m ∈ range (N + 1), A m * Real.exp (-(ρ * (1 + alph d L) * m)) ≤
      1 + a * (1 / (ρ * (1 + alph d L))) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]
    refine add_le_add (le_of_eq (by simp [hA, desc])) ?_
    refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hAa m) (Real.exp_pos _).le).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ha0
    have e1 : Ico 1 (N + 1) = Icc 1 N := by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [e1]
    exact exp_sum_le (by positivity) N
  have s2 : ∑ m ∈ range (N + 1), A m * (ρ * L) ≤ (N + 1) * (a * (ρ * L)) := by
    refine (Finset.sum_le_card_nsmul _ _ (a * (ρ * L)) fun m _ =>
      mul_le_mul_of_nonneg_right (hAa m) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s3 : ∑ m ∈ range (N + 1), ρ * ((d + 2) ^ L + 1) *
      (((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u], nb x m) ≤ (N + 1) * (ρ * ((d + 2) ^ L + 1) * BW) := by
    refine (Finset.sum_le_card_nsmul _ _ (ρ * ((d + 2) ^ L + 1) * BW) fun m hm => ?_).trans
      (le_of_eq ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_pre_le (by omega) hG u (h := fun y => if Bad y then 1 else 0)
        (fun y => by split_ifs <;> norm_num) m).trans (le_trans ?_ hBW)
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by have := Finset.mem_range.1 hm; omega)) fun l _ _ => ?_
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num)
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have s4 : ∑ m ∈ range (N + 1), A m * (m * (1 - ρ) ^ m * (ρ * E₁)) ≤ a * (E₁ / ρ) := by
    have hp : 0 ≤ 1 - ρ := by linarith
    have h2 : ∑ m ∈ range (N + 1), (m : ℝ) * (1 - ρ) ^ m ≤ 1 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact moment_sum_le h0.le h1 N
    calc ∑ m ∈ range (N + 1), A m * (m * (1 - ρ) ^ m * (ρ * E₁))
        ≤ ∑ m ∈ range (N + 1), a * (m * (1 - ρ) ^ m * (ρ * E₁)) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hAa m) (by positivity)
      _ = a * ((∑ m ∈ range (N + 1), (m : ℝ) * (1 - ρ) ^ m) * (ρ * E₁)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ a * (1 / ρ ^ 2 * (ρ * E₁)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (by positivity)) ha0
      _ = a * (E₁ / ρ) := by field_simp
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add s1 s2) s3) s4) h0.le).trans
    (le_of_eq ?_)
  have hα1 : 1 + alph d L ≠ 0 := by positivity
  field_simp

end CriticalMixing.IsingUpper.Influence
