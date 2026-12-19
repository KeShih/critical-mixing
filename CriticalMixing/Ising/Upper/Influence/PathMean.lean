import CriticalMixing.Ising.Upper.Influence.Product

/-!
# The mean of the product along a path

`expected_product`: for a path with `m` edges, `J` retained positions and density `ρ`,

`E ∏ ≤ ρ #bad + (1 - ρ) ^ m (exp (-ρ α J) + m · 2 d ^ L · ρ (e + 17 ρ (D + 1)))`.

The first term covers a pin on the path at a heavy position, where the factor is omitted. A pin at any other position
of the path makes the product vanish.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {r e ρ : ℝ} {D L : ℕ}
  {Bad Hv : List V → Prop} {x : List V} {u : V}

/-- The local factor, omitted at heavy nodes. -/
def gv (G : SimpleGraph V) (d : ℕ) (r : ℝ) (D : ℕ) (Hv : List V → Prop) (S : Finset V) (y : List V) : ℝ :=
  if Hv y then 1 else Gf G d r D S y

theorem gv_mem (hd : 2 ≤ d) (S : Finset V) (y : List V) :
    0 ≤ gv G d r D Hv S y ∧ gv G d r D Hv S y ≤ 1 := by
  unfold gv
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨Gf_nonneg hd S y, Gf_le_one hd S y⟩

/-- The labels of the nonroot positions of a path. -/
def labs (u : V) (x : List V) : Finset V := (Icc 1 (x.length - 1)).image fun i => lab u (pre x i)

theorem lab_pre_inj (hx : IsNode G x) :
    Set.InjOn (fun i => lab u (pre x i)) (Icc 1 (x.length - 1) : Finset ℕ) := by
  have key : ∀ {i j : ℕ}, i ≤ j → j < x.length → lab u (pre x i) = lab u (pre x j) → i = j := by
    intro i j hij hj h
    have h1 := eq_of_suffix_head (hx.pre hj).1 (pre_suffix_pre hij hj) (pre_ne_nil (by omega))
      (head_of_lab (pre_ne_nil (by omega)) (pre_ne_nil hj) h)
    have h2 := congrArg List.length h1
    rw [length_pre (by omega), length_pre hj] at h2
    omega
  intro i hi j hj h
  have hi' := (Finset.mem_Icc.1 (Finset.mem_coe.1 hi))
  have hj' := (Finset.mem_Icc.1 (Finset.mem_coe.1 hj))
  rcases le_total i j with h1 | h1
  · exact key h1 (by omega) h
  · exact (key h1 (by omega) h.symm).symm

theorem card_labs (hx : IsNode G x) : (labs u x).card = x.length - 1 := by
  rw [labs, Finset.card_image_of_injOn (lab_pre_inj hx), Nat.card_Icc]; omega

theorem side_lab_notMem (hG : ∀ v, G.degree v ≤ d + 1) (hx : Good G d r D L e Bad x) {t : SideIdx V}
    (ht : t ∈ sides G Bad L x) : lab u t.2 ∉ labs u x := by
  intro h
  obtain ⟨i, hi, hl⟩ := Finset.mem_image.1 h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := mem_sides.1 ht
  have hi' : i < x.length := by have := (Finset.mem_Icc.1 hi); omega
  have hq := (mem_ret.1 h1).1.2
  obtain ⟨-, -, -, hn, -⟩ := (mem_sideF hx.node (by omega)).1 h4
  exact side_off hG hx.node hx.clean h1 h2 h3 h4 hi'
    (head_of_lab hn.2.2 (pre_ne_nil hi') hl.symm)

/-- The pointwise bound for the product. -/
theorem product_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hLD : L ≤ D) (he : 0 ≤ e)
    (hx : Good G d r D L e Bad x) (hHv : ∀ y, Hv y → Bad y) (S : Finset V) :
    ∏ i ∈ Icc 1 (x.length - 1), gv G d r D Hv S (pre x i) ≤
      ∑ i ∈ Icc 1 (x.length - 1), (if Bad (pre x i) then 1 else 0) * pin (lab u (pre x i)) S +
      (free (labs u x) S * ∏ t ∈ sides G Bad L x,
          (if lab u t.2 ∈ S then 1 - kap (d : ℝ)⁻¹ L t.1.2 else 1) +
        ∑ i ∈ Icc 1 (x.length - 1), free (labs u x) S * Ef G d Bad L D e x u i S) := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hB : ∀ i ∈ Icc 1 (x.length - 1),
      0 ≤ (if Bad (pre x i) then (1 : ℝ) else 0) * pin (lab u (pre x i)) S := fun i _ =>
    mul_nonneg (by split_ifs <;> norm_num) (pin_nonneg _ _)
  have hP : 0 ≤ ∏ t ∈ sides G Bad L x, (if lab u t.2 ∈ S then 1 - kap (d : ℝ)⁻¹ L t.1.2 else 1) :=
    Finset.prod_nonneg fun t _ => by
      split_ifs
      · linarith [kap_le_one hb0.le hb L t.1.2]
      · exact zero_le_one
  have hE : ∀ i, 0 ≤ Ef G d Bad L D e x u i S := fun i => Ef_nonneg he i S
  by_cases hf : Disjoint (labs u x) S
  · have h1 : free (labs u x) S = 1 := ite_eq_left hf
    simp only [h1, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg hB))
    refine (prod_le_prod_add _ _ (fun i => Pf G d Bad L x u i S) (fun i => Ef G d Bad L D e x u i S)
      (fun i _ => gv_mem hd S _) (fun i _ => Pf_mem hd i S) (fun i _ => hE i) fun i hi => ?_).trans
      (add_le_add (prod_Pf_le hd S) le_rfl)
    by_cases h : Hv (pre x i)
    · have h2 : Pf G d Bad L x u i S = 1 := Finset.prod_eq_one fun t ht => ite_eq_right fun h' => by
        obtain ⟨⟨hq, -, -⟩, -⟩ := mem_sides.1 ht
        exact not_bad_of_le hx.node hq (Finset.mem_Icc.1 hi).1 h'.1.1
          (by have := h'.1.2; omega) (hHv _ h)
      rw [gv, ite_eq_left h, h2]; linarith [hE i]
    · rw [gv, ite_eq_right h]; exact site_le hd hG hLD he hx hi S
  · have h1 : free (labs u x) S = 0 := ite_eq_right hf
    simp only [h1, zero_mul, Finset.sum_const_zero, add_zero]
    obtain ⟨v, hv, hS⟩ := Finset.not_disjoint_iff.1 hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    by_cases h : Hv (pre x i)
    · refine (Finset.prod_le_one₀ (fun i _ => (gv_mem hd S _).1) fun i _ => (gv_mem hd S _).2).trans ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum hB hi)
      rw [ite_eq_left (hHv _ h), one_mul]; exact (ite_eq_left hS).symm
    · have h2 : gv G d r D Hv S (pre x i) = 0 := by
        rw [gv, ite_eq_right h]
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil
          (pre_ne_nil (x := x) (i := i) (by have := Finset.mem_Icc.1 hi; omega))
        simp only [hal, lab_cons] at hS
        rw [hal, Gf_of_mem hS]
      rw [Finset.prod_eq_zero hi h2]
      exact Finset.sum_nonneg hB

theorem sum_pow_le (hd : 2 ≤ d) (L : ℕ) : ∑ l ∈ Icc 1 L, d ^ l ≤ 2 * d ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    nlinarith [Nat.one_le_pow L d (by omega)]

/-- At most `2 d ^ L` side nodes are assigned to one position. -/
theorem card_rel_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hx : Good G d r D L e Bad x) {i : ℕ}
    (hi : i ∈ Icc 1 (x.length - 1)) : ((sides G Bad L x).filter (Rel L i)).card ≤ 2 * d ^ L := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have h1 : ((sides G Bad L x).filter (Rel L i)).card ≤
      ((Icc 1 L).biUnion fun l => desc G l (pre x i)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.2) ?_ ?_
    · intro t ht
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 ht
      obtain ⟨⟨-, h4, -⟩, -⟩ := mem_sides.1 h2
      refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨dep i t, Finset.mem_Icc.2 ⟨?_, h3.2⟩,
        side_mem_desc hx.node h2 h3.1⟩)
      unfold dep; omega
    · intro t ht t' ht' h
      have h2 := (Finset.mem_filter.1 ht).1
      exact sides_inj (u := (pre x i).head (pre_ne_nil (by omega))) hG hx h2 (Finset.mem_filter.1 ht').1
        (by simp only at h; rw [h])
  refine h1.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun l _ => ?_).trans (sum_pow_le hd L)))
  exact card_desc_le hG l (hx.node.pre (by omega)) (by rw [length_pre (by omega)]; omega)

/-- The mean of the error at one position. -/
theorem coinE_Ef_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 ≤ e)
    (hx : Good G d r D L e Bad x) {i : ℕ} (hi : i ∈ Icc 1 (x.length - 1)) :
    coinE ρ univ (fun S => free (labs u x) S * Ef G d Bad L D e x u i S) ≤
      (1 - ρ) ^ (x.length - 1) * (2 * (d : ℝ) ^ L * (ρ * (e + 17 * ρ * (D + 1)))) := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have hp : 0 ≤ (1 - ρ) ^ (x.length - 1) := pow_nonneg (by linarith) _
  have hcard := card_labs (u := u) hx.node
  have hacc : ∀ t ∈ (sides G Bad L x).filter (Rel L i),
      coinE ρ univ (fun S => free (labs u x) S * (pin (lab u t.2) S *
        (e + 17 * acc G (d : ℝ)⁻¹ (D + 1) (exc (lab u t.2) S) (pre x i)))) ≤
      (1 - ρ) ^ (x.length - 1) * (ρ * (e + 17 * ρ * (D + 1))) := by
    intro t ht
    have hz := side_lab_notMem (u := u) hG hx (Finset.mem_filter.1 ht).1
    set z := lab u t.2
    have e1 : ∀ S : Finset V, free (labs u x) S * (pin z S *
        (e + 17 * acc G (d : ℝ)⁻¹ (D + 1) (exc z S) (pre x i))) =
        e * (free (labs u x) S * pin z S) + 17 * ∑ k ∈ range (D + 1),
          ∑ y ∈ desc G k (pre x i), ((d : ℝ)⁻¹) ^ k * (free (labs u x) S * pin z S * exc z S y) := by
      intro S
      rw [acc]
      simp_rw [← Finset.mul_sum]
      rw [show ∀ a b c s : ℝ, a * (b * (c + 17 * s)) = c * (a * b) + 17 * (a * b * s) by
        intros; ring, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e1]
    rw [coinE_add, coinE_const_mul, coinE_const_mul, coinE_sum, coinE_one_pin ρ hz, hcard]
    have h2 : ∑ k ∈ range (D + 1), coinE ρ univ (fun S => ∑ y ∈ desc G k (pre x i),
        ((d : ℝ)⁻¹) ^ k * (free (labs u x) S * pin z S * exc z S y)) ≤
        (1 - ρ) ^ (x.length - 1) * ρ ^ 2 * (D + 1) := by
      have h3 := acc_le_of_le_one (by omega : 1 ≤ d) hG (D + 1) (F := fun _ => 1) (fun _ => le_rfl)
        (hx.node.pre (by omega : i < x.length)) (by rw [length_pre (by omega)]; omega)
      push_cast at h3
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (mul_nonneg hp (sq_nonneg ρ)))
      rw [acc, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [coinE_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [coinE_const_mul, mul_one, mul_comm _ (((d : ℝ)⁻¹) ^ k)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hzero : 0 ≤ (1 - ρ) ^ (x.length - 1) * ρ ^ 2 := mul_nonneg hp (sq_nonneg ρ)
      cases y with
      | nil => simp only [exc, mul_zero, coinE_const]; exact hzero
      | cons a l =>
        by_cases ha : a = z
        · have : ∀ S : Finset V, free (labs u x) S * pin z S * exc z S (a :: l) = 0 := fun S => by
            rw [exc, ite_eq_right fun h => h.2 ha, mul_zero]
          simp only [this, coinE_const]; exact hzero
        · have : ∀ S : Finset V, free (labs u x) S * pin z S * exc z S (a :: l) =
              free (labs u x) S * pin z S * pin a S := fun S => by simp [exc, pin, ha]
          simp only [this]
          rw [← hcard]
          exact coinE_two_pins h0 h1 hz ha
    nlinarith
  have e2 : ∀ S : Finset V, free (labs u x) S * Ef G d Bad L D e x u i S =
      ∑ t ∈ (sides G Bad L x).filter (Rel L i), free (labs u x) S * (pin (lab u t.2) S *
        (e + 17 * acc G (d : ℝ)⁻¹ (D + 1) (exc (lab u t.2) S) (pre x i))) := fun S => by
    rw [Ef, Finset.mul_sum]
  simp_rw [e2]
  rw [coinE_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ hacc).trans ?_
  rw [nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hp
  exact_mod_cast card_rel_le hd hG hx hi

/-- The total loss of the side nodes is at least `α` for each retained position. -/
theorem sum_kap_ge (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hx : Good G d r D L e Bad x) :
    (ret G Bad L x).card * alph d L ≤ ∑ t ∈ sides G Bad L x, kap (d : ℝ)⁻¹ L t.1.2 := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  rw [sides, Finset.sum_sigma, Finset.sum_product, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (side_card (by omega) hG hx.node hx.clean hq h1 h2)
    (kap_nonneg hb0.le hb h2)

/-- **The expected product along a path.** -/
theorem expected_product (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hLD : L ≤ D) (he : 0 ≤ e) (hx : Good G d r D L e Bad x) (hHv : ∀ y, Hv y → Bad y) (u : V) :
    coinE ρ univ (fun S => ∏ i ∈ Icc 1 (x.length - 1), gv G d r D Hv S (pre x i)) ≤
      ρ * ∑ i ∈ Icc 1 (x.length - 1), (if Bad (pre x i) then 1 else 0) +
        (1 - ρ) ^ (x.length - 1) * (Real.exp (-(ρ * (alph d L * (ret G Bad L x).card))) +
          (x.length - 1 : ℕ) * (2 * (d : ℝ) ^ L * (ρ * (e + 17 * ρ * (D + 1))))) := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hp : 0 ≤ (1 - ρ) ^ (x.length - 1) := pow_nonneg (by linarith) _
  refine (coinE_mono h0 h1 fun S _ => product_le (u := u) hd hG hLD he hx hHv S).trans ?_
  rw [coinE_add, coinE_add, coinE_sum, coinE_sum, mul_add]
  refine add_le_add (le_of_eq ?_) (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [coinE_const_mul, coinE_pin, mul_comm]
  · rw [coinE_labels ρ (labs u x) (sides G Bad L x) (fun t => lab u t.2)
      (fun t => 1 - kap (d : ℝ)⁻¹ L t.1.2) (fun t ht t' ht' h => sides_inj hG hx ht ht' h)
      fun t ht => side_lab_notMem hG hx ht, card_labs hx.node]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have h2 : ∏ t ∈ sides G Bad L x, (1 - ρ * (1 - (1 - kap (d : ℝ)⁻¹ L t.1.2))) ≤
        ∏ t ∈ sides G Bad L x, Real.exp (-(ρ * kap (d : ℝ)⁻¹ L t.1.2)) := by
      refine Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_
      · have := kap_le_one hb0.le hb L t.1.2
        nlinarith
      · have := Real.add_one_le_exp (-(ρ * kap (d : ℝ)⁻¹ L t.1.2))
        linarith
    refine h2.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [mul_comm]; exact sum_kap_ge hd hG hx
  · refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => coinE_Ef_le hd hG h0 h1 he hx hi).trans
      (le_of_eq ?_)
    rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring

end CriticalMixing.IsingUpper.Influence
