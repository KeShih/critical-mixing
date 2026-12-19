import CriticalMixing.Ising.Upper.Influence.Side
import CriticalMixing.Ising.Upper.Influence.Local
import CriticalMixing.Ising.Upper.Influence.Coins

/-!
# The expected product along a path (Step 3)

Fix a path `x` with `m` edges. `sides G Bad L x` is the set of all side nodes at retained positions `q` and depths
`1 ≤ j ≤ L`. The side node `t = ((q, j), y)` is assigned to the positions `i ≤ q` with `j + (q - i) ≤ L`.

* `site_le`: if no site of the path is pinned, the local factor at position `i` is at most the product `Pf` of
  the factors of the assigned pins, up to the error `Ef`.
* `prod_Pf_le`: the factors of one pin telescope.
* `expected_product`: the resulting bound for the mean of the product.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The current vertex of a node. The default is never used. -/
def lab (u : V) (y : List V) : V := y.headD u

theorem lab_cons (u a : V) (l : List V) : lab u (a :: l) = a := rfl

theorem head_of_lab {u : V} {y y' : List V} (hy : y ≠ []) (hy' : y' ≠ []) (h : lab u y = lab u y') :
    y.head? = y'.head? := by
  cases y with
  | nil => exact absurd rfl hy
  | cons a l =>
    cases y' with
    | nil => exact absurd rfl hy'
    | cons a' l' => simpa [lab_cons] using h

/-- The side nodes with their position and depth. -/
abbrev SideIdx (V : Type) := (_ : ℕ × ℕ) × List V

/-- All side nodes at retained positions. -/
def sides (G : SimpleGraph V) (Bad : List V → Prop) (L : ℕ) (x : List V) : Finset (SideIdx V) :=
  (ret G Bad L x ×ˢ Icc 1 L).sigma fun p => sideF G x p.1 p.2

theorem mem_sides {Bad : List V → Prop} {L : ℕ} {x : List V} {t : SideIdx V} :
    t ∈ sides G Bad L x ↔
      (t.1.1 ∈ ret G Bad L x ∧ 1 ≤ t.1.2 ∧ t.1.2 ≤ L) ∧ t.2 ∈ sideF G x t.1.1 t.1.2 := by
  rw [sides, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc]

/-- The side node `t` is assigned to the position `i`. -/
def Rel (L i : ℕ) (t : SideIdx V) : Prop := i ≤ t.1.1 ∧ t.1.2 + (t.1.1 - i) ≤ L

/-- The distance from the node at position `i` to the side node. -/
def dep (i : ℕ) (t : SideIdx V) : ℕ := t.1.2 + (t.1.1 - i)

/-- The product of the factors of the pins assigned to the position `i`. -/
def Pf (G : SimpleGraph V) (d : ℕ) (Bad : List V → Prop) (L : ℕ) (x : List V) (u : V) (i : ℕ)
    (S : Finset V) : ℝ :=
  ∏ t ∈ sides G Bad L x, if Rel L i t ∧ lab u t.2 ∈ S then phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) else 1

/-- The indicator that the current vertex is pinned and differs from `z`. -/
def exc (z : V) (S : Finset V) : List V → ℝ
  | [] => 0
  | a :: _ => if a ∈ S ∧ a ≠ z then 1 else 0

theorem exc_nonneg (z : V) (S : Finset V) (y : List V) : 0 ≤ exc z S y := by
  cases y with
  | nil => exact le_rfl
  | cons a l => change (0 : ℝ) ≤ if _ then _ else _; split_ifs <;> norm_num

theorem exc_eq_chg {z : V} {S : Finset V} (hz : z ∈ S) : chg S {z} = exc z S := by
  funext y
  cases y with
  | nil => rfl
  | cons a l =>
    change (if _ then _ else _) = if _ then _ else _
    by_cases h1 : a = z
    · subst h1; simp [hz]
    · by_cases h2 : a ∈ S <;> simp [h1, h2]

/-- The error at the position `i`. -/
def Ef (G : SimpleGraph V) (d : ℕ) (Bad : List V → Prop) (L D : ℕ) (e : ℝ) (x : List V) (u : V) (i : ℕ)
    (S : Finset V) : ℝ :=
  ∑ t ∈ (sides G Bad L x).filter (Rel L i),
    pin (lab u t.2) S * (e + 17 * acc G (d : ℝ)⁻¹ (D + 1) (exc (lab u t.2) S) (pre x i))

/-- The hypotheses on the path: nodes that are not bad are clean and respond to a single pin. -/
structure Good (G : SimpleGraph V) (d : ℕ) (r : ℝ) (D L : ℕ) (e : ℝ) (Bad : List V → Prop) (x : List V) :
    Prop where
  node : IsNode G x
  clean : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → Clean d G (2 * L) (pre x i)
  single : ∀ i ∈ Icc 1 (x.length - 1), ¬Bad (pre x i) → ∀ (l : ℕ) (z : V) (t : List V), 1 ≤ l → l ≤ L →
    z :: t ∈ desc G l (pre x i) → Gf G d r D {z} (pre x i) ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) + e

variable {r e : ℝ} {D L : ℕ} {Bad : List V → Prop} {x : List V} {u : V}

theorem phi_pow_mem (hd : 2 ≤ d) (l : ℕ) : 0 ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) ∧
    phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) ≤ 1 := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  have h : |((d : ℝ)⁻¹) ^ l| ≤ 1 := by
    rw [abs_of_nonneg hp0]; exact pow_le_one₀ hb0.le (by linarith)
  exact ⟨phi_nonneg hb0.le hb h, phi_le_one hb0.le hb h⟩

theorem Pf_factor_mem (hd : 2 ≤ d) (i : ℕ) (S : Finset V) (t : SideIdx V) :
    0 ≤ (if Rel L i t ∧ lab u t.2 ∈ S then phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) else 1) ∧
      (if Rel L i t ∧ lab u t.2 ∈ S then phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) else 1) ≤ 1 := by
  split_ifs
  · exact phi_pow_mem hd _
  · exact ⟨zero_le_one, le_rfl⟩

theorem Pf_mem (hd : 2 ≤ d) (i : ℕ) (S : Finset V) :
    0 ≤ Pf G d Bad L x u i S ∧ Pf G d Bad L x u i S ≤ 1 :=
  ⟨Finset.prod_nonneg fun t _ => (Pf_factor_mem hd i S t).1,
    Finset.prod_le_one₀ (fun t _ => (Pf_factor_mem hd i S t).1) fun t _ => (Pf_factor_mem hd i S t).2⟩

theorem acc_exc_nonneg (z : V) (S : Finset V) (n : ℕ) (y : List V) :
    0 ≤ acc G (d : ℝ)⁻¹ n (exc z S) y :=
  acc_nonneg (by positivity) fun _ _ _ => exc_nonneg _ _ _

theorem Ef_nonneg (he : 0 ≤ e) (i : ℕ) (S : Finset V) : 0 ≤ Ef G d Bad L D e x u i S :=
  Finset.sum_nonneg fun t _ => mul_nonneg (pin_nonneg _ _) (by
    have := acc_exc_nonneg (G := G) (d := d) (lab u t.2) S (D + 1) (pre x i); linarith)

/-- A side node assigned to `i` is a descendant of the node at position `i`. -/
theorem side_mem_desc (hx : IsNode G x) {t : SideIdx V} (ht : t ∈ sides G Bad L x) {i : ℕ}
    (hi : i ≤ t.1.1) : t.2 ∈ desc G (dep i t) (pre x i) := by
  obtain ⟨⟨h1, -, -⟩, h2⟩ := mem_sides.1 ht
  have hq := (mem_ret.1 h1).1.2
  obtain ⟨w, hw, hl, hn, -⟩ := (mem_sideF hx (by omega)).1 h2
  refine (mem_desc (hx.pre (by omega))).2 ⟨hn, ?_, ?_⟩
  · rw [hw]; exact (pre_suffix_pre hi (by omega)).trans (List.suffix_append _ _)
  · rw [hw, List.length_append, length_pre (by omega), length_pre (by omega), hl, dep]; omega

theorem sides_inj (hG : ∀ v, G.degree v ≤ d + 1) (hx : Good G d r D L e Bad x) {t t' : SideIdx V}
    (ht : t ∈ sides G Bad L x) (ht' : t' ∈ sides G Bad L x) (h : lab u t.2 = lab u t'.2) : t = t' := by
  obtain ⟨⟨q, j⟩, y⟩ := t
  obtain ⟨⟨q', j'⟩, y'⟩ := t'
  obtain ⟨⟨h1, -, h2⟩, h3⟩ := mem_sides.1 ht
  obtain ⟨⟨h1', -, h2'⟩, h3'⟩ := mem_sides.1 ht'
  simp only at h1 h2 h3 h1' h2' h3' h
  have hn := (mem_sideF hx.node (by have := (mem_ret.1 h1).1.2; omega)).1 h3
  have hn' := (mem_sideF hx.node (by have := (mem_ret.1 h1').1.2; omega)).1 h3'
  obtain ⟨-, -, -, hn, -⟩ := hn
  obtain ⟨-, -, -, hn', -⟩ := hn'
  obtain ⟨rfl, rfl, rfl⟩ := side_inj hG hx.node hx.clean h1 h1' h2 h2' h3 h3'
    (head_of_lab hn.2.2 hn'.2.2 h)
  rfl

/-- **The local factor against the assigned pins.** -/
theorem site_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hLD : L ≤ D) (he : 0 ≤ e)
    (hx : Good G d r D L e Bad x) {i : ℕ} (hi : i ∈ Icc 1 (x.length - 1)) (S : Finset V) :
    Gf G d r D S (pre x i) ≤ Pf G d Bad L x u i S + Ef G d Bad L D e x u i S := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  by_cases hex : ∃ t ∈ sides G Bad L x, Rel L i t ∧ lab u t.2 ∈ S
  swap
  · have h1 : Pf G d Bad L x u i S = 1 := Finset.prod_eq_one fun t ht =>
      ite_eq_right fun h => hex ⟨t, ht, h⟩
    rw [h1]
    linarith [Gf_le_one (G := G) (r := r) (D := D) hd S (pre x i),
      Ef_nonneg (G := G) (d := d) (Bad := Bad) (L := L) (D := D) (x := x) (u := u) he i S]
  obtain ⟨t, ht, hrel, hS⟩ := hex
  set z := lab u t.2 with hz
  set A := acc G (d : ℝ)⁻¹ (D + 1) (exc z S) (pre x i) with hA
  have hA0 : 0 ≤ A := acc_exc_nonneg z S (D + 1) _
  have hdesc := side_mem_desc hx.node ht hrel.1
  obtain ⟨⟨hq, hj1, hjL⟩, -⟩ := mem_sides.1 ht
  have hnb : ¬Bad (pre x i) := not_bad_of_le hx.node hq hi1 hrel.1 (by have := hrel.2; omega)
  -- the pin `z` alone
  have h1 : Gf G d r D {z} (pre x i) ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) + e := by
    have hne : t.2 ≠ [] := (isNode_of_mem_desc (hx.node.pre (by omega)) hdesc).2.2
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    have hza : z = a := by rw [hz, hal, lab_cons]
    rw [hza]
    exact hx.single i hi hnb (dep i t) a l (by unfold dep; omega) hrel.2 (hal ▸ hdesc)
  have h2 := Gf_sens_aux (G := G) (r := r) (D := D) hd S {z} (pre x i)
  rw [exc_eq_chg hS] at h2
  -- the other factors of `Pf`
  have h3 : phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) - A ≤ Pf G d Bad L x u i S := by
    set F : SideIdx V → ℝ := fun t =>
      if Rel L i t ∧ lab u t.2 ∈ S then phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) else 1 with hF
    have hFt : F t = phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t) := ite_eq_left ⟨hrel, hS⟩
    have e1 : Pf G d Bad L x u i S = F t * ∏ t' ∈ (sides G Bad L x).erase t, F t' :=
      (Finset.mul_prod_erase _ F ht).symm
    have h4 := one_sub_sum_le_prod' ((sides G Bad L x).erase t) F fun t' _ => Pf_factor_mem hd i S t'
    have h5 : ∑ t' ∈ (sides G Bad L x).erase t, (1 - F t') ≤ A := by
      set T := ((sides G Bad L x).erase t).filter fun t' => Rel L i t' ∧ lab u t'.2 ∈ S with hT
      have e2 : ∑ t' ∈ (sides G Bad L x).erase t, (1 - F t') = ∑ t' ∈ T, (1 - F t') := by
        rw [hT, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        simp only [hF]
        split_ifs <;> simp
      have hTmem : ∀ t' ∈ T, t' ∈ sides G Bad L x ∧ t' ≠ t ∧ Rel L i t' ∧ lab u t'.2 ∈ S := by
        intro t' h
        obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h
        obtain ⟨h8, h9⟩ := Finset.mem_erase.1 h6
        exact ⟨h9, h8, h7⟩
      set f : SideIdx V → (_ : ℕ) × List V := fun t' => ⟨dep i t', t'.2⟩ with hf
      set U := (range (D + 1)).sigma fun k => desc G k (pre x i) with hU
      have hinj : Set.InjOn f T := by
        intro t₁ h₁ t₂ h₂ h
        have h' : t₁.2 = t₂.2 := by
          simp only [hf, Sigma.mk.injEq, heq_eq_eq] at h; exact h.2
        exact sides_inj (u := u) hG hx (hTmem _ h₁).1 (hTmem _ h₂).1 (by rw [h'])
      have hsub : T.image f ⊆ U := by
        intro p hp
        obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨h6, -, h7, -⟩ := hTmem t' ht'
        refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, side_mem_desc hx.node h6 h7.1⟩
        have := h7.2
        simp only [hf, dep]; omega
      have e3 : A = ∑ p ∈ U, ((d : ℝ)⁻¹) ^ p.1 * exc z S p.2 := by
        rw [hU, Finset.sum_sigma, hA, acc]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      rw [e2, e3]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (by positivity) (exc_nonneg _ _ _))
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun t' ht' => ?_
      obtain ⟨h6, h7, h8, h9⟩ := hTmem t' ht'
      have h10 : F t' = phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ dep i t') := ite_eq_left ⟨h8, h9⟩
      have h11 : exc z S t'.2 = 1 := by
        have hne : lab u t'.2 ≠ z := fun h => h7 (sides_inj (u := u) hG hx h6 ht h)
        have hnil : t'.2 ≠ [] :=
          (isNode_of_mem_desc (hx.node.pre (by omega)) (side_mem_desc hx.node h6 h8.1)).2.2
        obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hnil
        rw [hal, lab_cons] at h9 hne
        rw [hal]; exact ite_eq_left ⟨h9, hne⟩
      simp only [hf]
      rw [h10, h11, mul_one]
      exact one_sub_phi_pow_le hb0.le hb _
    have h6 := phi_pow_mem hd (dep i t)
    rw [e1, hFt]
    have h7 : 1 - A ≤ ∏ t' ∈ (sides G Bad L x).erase t, F t' := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 h6.1
    nlinarith
  -- the error term of `t`
  have h4 : e + 17 * A ≤ Ef G d Bad L D e x u i S := by
    have h5 := Finset.single_le_sum (s := (sides G Bad L x).filter (Rel L i))
      (f := fun t => pin (lab u t.2) S *
        (e + 17 * acc G (d : ℝ)⁻¹ (D + 1) (exc (lab u t.2) S) (pre x i)))
      (fun t _ => mul_nonneg (pin_nonneg _ _) (by
        have := acc_exc_nonneg (G := G) (d := d) (lab u t.2) S (D + 1) (pre x i); linarith))
      (Finset.mem_filter.2 ⟨ht, hrel⟩)
    refine le_trans (le_of_eq ?_) h5
    simp only [← hz, ← hA]
    rw [pin, ite_eq_left hS, one_mul]
  linarith

/-- **Telescoping** over the positions. -/
theorem prod_Pf_le (hd : 2 ≤ d) (S : Finset V) :
    ∏ i ∈ Icc 1 (x.length - 1), Pf G d Bad L x u i S ≤
      ∏ t ∈ sides G Bad L x, if lab u t.2 ∈ S then 1 - kap (d : ℝ)⁻¹ L t.1.2 else 1 := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  unfold Pf
  rw [Finset.prod_comm]
  refine Finset.prod_le_prod₀ (fun t _ => Finset.prod_nonneg fun i _ => (Pf_factor_mem hd i S t).1)
    fun t ht => ?_
  obtain ⟨⟨hq, hj1, hjL⟩, -⟩ := mem_sides.1 ht
  obtain ⟨⟨hLq, hqm⟩, -⟩ := mem_ret.1 hq
  by_cases hS : lab u t.2 ∈ S
  · rw [ite_eq_left hS]
    refine le_trans (le_of_eq ?_) (prod_phi_le hb0.le hb hj1 hjL)
    simp only [hS, and_true]
    rw [← Finset.prod_filter]
    refine Finset.prod_nbij' (fun i => t.1.1 - i) (fun s => t.1.1 - s) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range]; omega
    · intro s hs
      rw [Finset.mem_range] at hs
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩ <;> omega
    · intro i hi
      obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hi
      omega
    · intro s hs
      rw [Finset.mem_range] at hs; omega
    · intro i _; rfl
  · rw [ite_eq_right hS]
    exact le_of_eq (Finset.prod_eq_one fun i _ => ite_eq_right fun h => hS h.2)

end CriticalMixing.IsingUpper.Influence
