import CriticalMixing.Ising.Upper.Influence.RootMean
import CriticalMixing.Shared.Square
import Mathlib.Algebra.Field.GeomSum

/-!
# Sensitivity and tails at the root (Step 4)

* `acc_label_le`: the weight of the descendants of `x` with label `z` is at most the path weight from the current
  vertex of `x` to `z`.
* `Y0_sens`: changing the pin at `z` changes `Y0` by at most `sens z`.
* `sens_le`, `sum_sens_sq_le`: the largest sensitivity and the sum of squares.
* `Y1`, `Y1_mean`: the paths with more than `N` edges.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {r ρ h : ℝ} {D N : ℕ}
  {Hv : List V → Prop} {u : V}

/-! ### Descendants with a given label -/

/-- The indicator that the current vertex is `z`. -/
def isLab (z : V) : List V → ℝ
  | [] => 0
  | a :: _ => if a = z then 1 else 0

theorem isLab_nonneg (z : V) (y : List V) : 0 ≤ isLab z y := by
  cases y with
  | nil => exact le_rfl
  | cons a l => change (0 : ℝ) ≤ if _ then _ else _; split_ifs <;> norm_num

theorem chg_insert_erase (z : V) (S : Finset V) : chg (insert z S) (S.erase z) = isLab z := by
  funext y
  cases y with
  | nil => rfl
  | cons a l =>
    change (if _ then _ else _) = if _ then _ else _
    by_cases h : a = z
    · simp [h]
    · simp [h]

theorem card_label_le (z : V) (k : ℕ) {a : V} {l : List V} (hx : IsNode G (a :: l)) :
    ∑ y ∈ desc G k (a :: l), isLab z y ≤ ((Shared.simplePaths G a z k).card : ℝ) := by
  have h1 : ∑ y ∈ desc G k (a :: l), isLab z y =
      (((desc G k (a :: l)).filter fun y => y.head? = some z).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    cases y with
    | nil => simp [isLab]
    | cons c t => simp [isLab]
  rw [h1, Shared.card_simplePaths_comm]
  norm_cast
  refine Finset.card_le_card_of_injOn (fun y => y.take (k + 1)) ?_ ?_
  · intro y hy
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
    obtain ⟨h4, ⟨w, rfl⟩, h6⟩ := (mem_desc hx).1 h2
    have hw : w.length = k := by rw [List.length_append] at h6; omega
    have e : (w ++ a :: l).take (k + 1) = w ++ [a] := by
      rw [List.take_append, List.take_of_length_le (by omega), hw]; simp
    refine Finset.mem_coe.2 (Shared.mem_simplePaths.2 ?_)
    simp only [e]
    have hp : w ++ [a] <+: w ++ a :: l := ⟨l, by simp⟩
    refine ⟨h4.1.sublist hp.sublist, h4.2.1.prefix hp, ?_, by simp, by simp [hw]⟩
    rw [← h3]; cases w <;> simp
  · intro y hy y' hy' h2
    obtain ⟨-, ⟨w, rfl⟩, h6⟩ := (mem_desc hx).1 (Finset.mem_filter.1 hy).1
    obtain ⟨-, ⟨w', rfl⟩, h6'⟩ := (mem_desc hx).1 (Finset.mem_filter.1 hy').1
    have hw : w.length = k := by rw [List.length_append] at h6; omega
    have hw' : w'.length = k := by rw [List.length_append] at h6'; omega
    have e : ∀ w : List V, w.length = k → (w ++ a :: l).take (k + 1) = w ++ [a] := fun w hw => by
      rw [List.take_append, List.take_of_length_le (by omega), hw]; simp
    simp only [e w hw, e w' hw'] at h2
    rw [List.append_cancel_right h2]

theorem acc_label_le (z : V) (n : ℕ) {a : V} {l : List V} (hx : IsNode G (a :: l)) :
    acc G (d : ℝ)⁻¹ (n + 1) (isLab z) (a :: l) ≤ Shared.pathWeight G d n a z := by
  refine Finset.sum_le_sum fun k _ => ?_
  rw [inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (card_label_le z k hx) (by positivity)

/-! ### Sensitivity -/

/-- The weight of a vertex that is not heavy. -/
def light (G : SimpleGraph V) (d N : ℕ) (h : ℝ) (u v : V) : ℝ :=
  if h < Shared.pathWeight G d N v u then 0 else Shared.pathWeight G d N v u

theorem light_nonneg (v : V) : 0 ≤ light G d N h u v := by
  unfold light; split_ifs
  · exact le_rfl
  · exact Shared.pathWeight_nonneg G d N v u

theorem light_le (hh : 0 ≤ h) (v : V) : light G d N h u v ≤ h := by
  unfold light; split_ifs with h'
  · exact hh
  · exact not_lt.1 h'

/-- A node is heavy if the path weight of its current vertex exceeds `h`. -/
def Heavy (G : SimpleGraph V) (d N : ℕ) (h : ℝ) (u : V) (y : List V) : Prop :=
  h < Shared.pathWeight G d N (lab u y) u

/-- The bound for the effect of the pin at `z` on `Y0`. -/
def sens (G : SimpleGraph V) (d N D : ℕ) (h ρ : ℝ) (u z : V) : ℝ :=
  16 * (ρ * (N + 1)) * ∑ v, light G d N h u v * Shared.pathWeight G d D v z

theorem Y0_sens (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ ρ) (z : V) (S : Finset V) :
    |Y0 G d r D (Heavy G d N h u) ρ N u (insert z S) - Y0 G d r D (Heavy G d N h u) ρ N u (S.erase z)| ≤
      sens G d N D h ρ u z := by
  set Hv := Heavy G d N h u with hHv
  set S₁ := insert z S
  set S₂ := S.erase z
  set ψ : List V → ℝ := fun y =>
    if Hv y then 0 else 16 * Shared.pathWeight G d D (lab u y) z with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by
    simp only [hψ]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (Shared.pathWeight_nonneg _ _ _ _ _)
  have h1 : ∀ y, IsNode G y → |gv G d r D Hv S₁ y - gv G d r D Hv S₂ y| ≤ ψ y := by
    intro y hy
    simp only [gv, hψ]
    split_ifs
    · simp
    · refine (Gf_sens hd S₁ S₂ y).trans ?_
      rw [chg_insert_erase]
      cases y with
      | nil => exact absurd rfl hy.2.2
      | cons a l => exact mul_le_mul_of_nonneg_left (acc_label_le z D hy) (by norm_num)
  have hlev : ∀ m ∈ range (N + 1), |((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u],
      ∏ i ∈ Icc 1 m, gv G d r D Hv S₁ (pre x i) - ((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u],
      ∏ i ∈ Icc 1 m, gv G d r D Hv S₂ (pre x i)| ≤
      ∑ v, 16 * (light G d N h u v * Shared.pathWeight G d D v z) := by
    intro m hm
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |∑ x ∈ desc G m [u], (∏ i ∈ Icc 1 m, gv G d r D Hv S₁ (pre x i) -
        ∏ i ∈ Icc 1 m, gv G d r D Hv S₂ (pre x i))| ≤
        ∑ x ∈ desc G m [u], ∑ i ∈ Icc 1 m, ψ (pre x i) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      refine (abs_prod_sub_le _ _ _ (fun i _ => gv_mem hd S₁ _) fun i _ => gv_mem hd S₂ _).trans ?_
      refine Finset.sum_le_sum fun i hi => h1 _ ((isNode_of_mem_level hx).pre ?_)
      rw [length_of_mem_level hx]; have := (Finset.mem_Icc.1 hi).2; omega
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      ((sum_pre_le (by omega) hG u hψ0 m).trans ?_)
    have h3 : ∑ l ∈ Icc 1 m, ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], ψ x ≤
        ∑ l ∈ range (N + 1), ((d : ℝ)⁻¹) ^ l * ∑ x ∈ desc G l [u], ψ x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hψ0 x)
      have := Finset.mem_Icc.1 hl; have := Finset.mem_range.1 hm
      exact Finset.mem_range.2 (by omega)
    refine h3.trans (le_of_eq ?_)
    rw [sum_levels_head u N (fun v => if h < Shared.pathWeight G d N v u then 0 else
      16 * Shared.pathWeight G d D v z) ψ fun a l => rfl]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold light
    split_ifs <;> ring
  unfold Y0
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ hlev)) h0).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sens]
  push_cast; ring

/-! ### Rows of path weights -/

theorem row_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) (x : V) :
    ∑ z, Shared.pathWeight G d n x z ≤ 2 * (n + 1) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  unfold Shared.pathWeight
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 2 fun j _ => ?_).trans (le_of_eq ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := Shared.sum_pathWeight_zero_le G x
      simp only [pow_zero, div_one]; linarith
    · refine (Shared.sum_pathWeight_level_le (by omega) hG x hj).trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
  · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem col_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) (z : V) :
    ∑ x, Shared.pathWeight G d n x z ≤ 2 * (n + 1) := by
  simp_rw [Shared.pathWeight_comm G d n _ z]; exact row_le hd hG n z

theorem sens_nonneg (h0 : 0 ≤ ρ) (z : V) : 0 ≤ sens G d N D h ρ u z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ =>
    mul_nonneg (light_nonneg v) (Shared.pathWeight_nonneg _ _ _ _ _))

theorem sens_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ ρ) (hh : 0 ≤ h) (z : V) :
    sens G d N D h ρ u z ≤ 16 * (ρ * (N + 1)) * (h * (2 * (D + 1))) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ v, light G d N h u v * Shared.pathWeight G d D v z
      ≤ ∑ v, h * Shared.pathWeight G d D v z := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (light_le hh v) (Shared.pathWeight_nonneg _ _ _ _ _)
    _ = h * ∑ v, Shared.pathWeight G d D v z := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (col_le hd hG D z) hh

/-- The sum of the squares, from the Schur bound for the path weights. -/
theorem sum_sens_sq_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {Q : ℝ}
    (hQ : ∑ v, Shared.pathWeight G d N u v ^ 2 ≤ Q) :
    ∑ z, sens G d N D h ρ u z ^ 2 ≤ (16 * (ρ * (N + 1))) ^ 2 * ((2 * (D + 1)) ^ 2 * Q) := by
  set R : ℝ := 2 * (D + 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set W := fun v z => Shared.pathWeight G d D v z with hW
  set w := light G d N h u with hw
  have hW0 : ∀ v z, 0 ≤ W v z := fun v z => Shared.pathWeight_nonneg _ _ _ _ _
  have h1 : ∀ z, (∑ v, w v * W v z) ^ 2 ≤ R * ∑ v, w v ^ 2 * W v z := by
    intro z
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun v => W v z)
      (g := fun v => w v ^ 2 * W v z) (fun v _ => hW0 v z) (fun v _ => mul_nonneg (sq_nonneg _) (hW0 v z))
      fun v _ => le_of_eq (by ring)).trans ?_
    exact mul_le_mul_of_nonneg_right (col_le hd hG D z)
      (Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (hW0 v z))
  have h2 : ∑ v, w v ^ 2 ≤ Q := by
    refine (Finset.sum_le_sum fun v _ => ?_).trans hQ
    rw [Shared.pathWeight_comm G d N u v]
    refine pow_le_pow_left₀ (light_nonneg v) ?_ 2
    change light G d N h u v ≤ _
    unfold light; split_ifs
    · exact Shared.pathWeight_nonneg _ _ _ _ _
    · exact le_rfl
  simp only [sens, mul_pow]
  rw [← Finset.mul_sum, ← mul_pow, ← mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ z, (∑ v, w v * W v z) ^ 2 ≤ ∑ z, R * ∑ v, w v ^ 2 * W v z := Finset.sum_le_sum fun z _ => h1 z
    _ = R * ∑ v, w v ^ 2 * ∑ z, W v z := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ R * ∑ v, w v ^ 2 * R := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (row_le hd hG D v) (sq_nonneg _)) hR0
    _ = R ^ 2 * ∑ v, w v ^ 2 := by rw [← Finset.sum_mul]; ring
    _ ≤ R ^ 2 * Q := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Long paths -/

/-- The contribution of the paths with more than `N` edges. -/
def Y1 (G : SimpleGraph V) (d : ℕ) (r : ℝ) (D : ℕ) (ρ : ℝ) (N : ℕ) (u : V) (S : Finset V) : ℝ :=
  ρ * ∑ m ∈ Ico (N + 1) (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
    ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i)

theorem Y1_nonneg (hd : 2 ≤ d) (h0 : 0 ≤ ρ) (S : Finset V) : 0 ≤ Y1 G d r D ρ N u S :=
  mul_nonneg h0 (Finset.sum_nonneg fun m _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => Gf_nonneg hd S _))

theorem prod_le_free (hd : 2 ≤ d) {m : ℕ} {x : List V} (hm : x ∈ desc G m [u]) (S : Finset V) :
    ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i) ≤ free (labs u x) S := by
  have hl := length_of_mem_level hm
  unfold free
  split_ifs with hf
  · exact Finset.prod_le_one₀ (fun i _ => Gf_nonneg hd S _) fun i _ => Gf_le_one hd S _
  · obtain ⟨v, hv, hS⟩ := Finset.not_disjoint_iff.1 hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [show x.length - 1 = m by omega] at hi
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil
      (pre_ne_nil (x := x) (i := i) (by have := Finset.mem_Icc.1 hi; omega))
    rw [hal, lab_cons] at hS
    exact le_of_eq (Finset.prod_eq_zero hi (by rw [hal, Gf_of_mem hS]))

theorem tail_geom {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (a c : ℕ) :
    ∑ m ∈ Ico a c, p ^ m ≤ p ^ a / (1 - p) := by
  rcases le_total a c with hac | hac
  · rw [geom_sum_Ico' h1.ne hac]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 c]) (by linarith)
  · rw [Finset.Ico_eq_empty_of_le hac, Finset.sum_empty]
    exact div_nonneg (pow_nonneg h0 _) (by linarith)

theorem Y1_mean (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    coinE ρ univ (Y1 G d r D ρ N u) ≤ 2 * (1 - ρ) ^ (N + 1) := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hp : 0 ≤ 1 - ρ := by linarith
  have hlev : ∀ m, coinE ρ univ (fun S => ((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u],
      ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i)) ≤ 2 * (1 - ρ) ^ m := by
    intro m
    rw [coinE_const_mul, coinE_sum]
    have h2 : ∀ x ∈ desc G m [u], coinE ρ univ (fun S => ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i)) ≤
        (1 - ρ) ^ m := by
      intro x hx
      refine (coinE_mono h0.le h1 fun S _ => prod_le_free hd hx S).trans (le_of_eq ?_)
      have hl := length_of_mem_level hx
      rw [coinE_free, card_labs (isNode_of_mem_level hx), show x.length - 1 = m by omega]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ h2) (by positivity)).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((level_le' (by omega) hG u m).trans ?_) (pow_nonneg hp m)
    linarith
  have e : coinE ρ univ (Y1 G d r D ρ N u) = ρ * ∑ m ∈ Ico (N + 1) (Fintype.card V),
      coinE ρ univ (fun S => ((d : ℝ)⁻¹) ^ m * ∑ x ∈ desc G m [u],
        ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i)) := by
    rw [← coinE_sum, ← coinE_const_mul]; rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hlev m) h0.le).trans ?_
  rw [← Finset.mul_sum]
  have h3 := tail_geom hp (by linarith : 1 - ρ < 1) (N + 1) (Fintype.card V)
  rw [show 1 - (1 - ρ) = ρ by ring, le_div_iff₀ h0] at h3
  linarith

/-- Markov's inequality. -/
theorem markov (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) {t : ℝ} (ht : 0 < t) :
    coinE ρ univ (fun S => if t < f S then 1 else 0) ≤ coinE ρ univ f / t := by
  rw [div_eq_inv_mul, ← coinE_const_mul]
  refine coinE_mono h0 h1 fun S _ => ?_
  split_ifs with h
  · rw [le_inv_mul_iff₀ ht]; linarith
  · exact mul_nonneg (by positivity) (hf S)

end CriticalMixing.IsingUpper.Influence
