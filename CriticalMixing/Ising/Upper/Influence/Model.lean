import CriticalMixing.Ising.Upper.Influence.Local
import CriticalMixing.Ising.Upper.Recursion.Covariance
import CriticalMixing.Ising.Upper.Recursion.MeanResponse

/-!
# The influence of a free site in terms of the local factors

`influence_le`: for all pin values and all fields of size at most `r`, the sum of the covariances with a free site
`u`, divided by its variance, is at most the sum over the simple paths `x` from `u` of
`b ^ m ∏_{1 ≤ i ≤ m} G(pre x i)`. The bound depends on the pinned set only.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

theorem children_eq {x : List V} (hx : IsNode G x) : children G x = ch G x := by
  cases x with
  | nil => exact absurd rfl hx.2.2
  | cons a l => ext y; rw [mem_children (List.nodup_cons.1 hx.1).1, mem_ch]

/-- The product over the positions of a path, in the order of `pathProd`. -/
theorem prod_pre {m : ℕ} {x : List V} (hm : x.length = m + 1) (F : List V → ℝ) :
    ∏ i ∈ range m, F (x.drop i) = ∏ i ∈ Icc 1 m, F (pre x i) := by
  refine Finset.prod_nbij' (fun i => m - i) (fun i => m - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i hi; rw [Finset.mem_range] at hi; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [pre, hm, show m + 1 - 1 - (m - i) = i by omega]

variable {S : Finset V} {τ : V → Bool} {g : V → ℝ} {q r : ℝ}

/-- The choice made by the Ising law itself. -/
def actual (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) (q : ℝ) : Choice V where
  bd x := Real.artanh (Real.tanh q * nodeMean (fun _ => q) G S τ g x)
  sg := τ
  fld
    | [] => 0
    | a :: l => g a + shift (fun _ => q) G (a :: l) a

theorem msg_actual (hq : Real.tanh q = (d : ℝ)⁻¹) (n : ℕ) : ∀ x, IsNode G x →
    msg G (d : ℝ)⁻¹ S (actual G S τ g q) n x =
      Real.artanh ((d : ℝ)⁻¹ * nodeMean (fun _ => q) G S τ g x) := by
  induction n with
  | zero => intro x _; simp only [msg, actual, hq]
  | succ n ih =>
    intro x hx
    cases x with
    | nil => exact absurd rfl hx.2.2
    | cons a l =>
      by_cases h : a ∈ S
      · rw [msg_of_mem _ n h, nodeMean_of_mem h]
        have hb : |(d : ℝ)⁻¹| < 1 := by rw [← hq]; exact Real.abs_tanh_lt_one q
        change spin (τ a) * _ = _
        cases τ a
        · simp [spin, artanh_neg' hb]
        · simp [spin]
      · rw [msg_of_notMem _ n h, msgf, top, Finset.sum_congr rfl fun y hy => ih _ (hx.cons hy)]
        have h1 := artanh_nodeMean (J := fun _ => q) (G := G) (τ := τ) (g := g) h l
        simp only [hq] at h1
        rw [children_eq hx] at h1
        change Real.artanh ((d : ℝ)⁻¹ * Real.tanh (g a + shift (fun _ => q) G (a :: l) a + _)) = _
        rw [← h1, Real.tanh_artanh]
        have := abs_lt.1 (abs_nodeMean_lt (J := fun _ => q) (G := G) (τ := τ) (g := g) h l)
        exact ⟨this.1, this.2⟩

theorem tanh_top_actual (hq : Real.tanh q = (d : ℝ)⁻¹) (n : ℕ) {a : V} {l : List V}
    (hx : IsNode G (a :: l)) (h : a ∉ S) :
    Real.tanh (top G (d : ℝ)⁻¹ S (actual G S τ g q) n (a :: l)) =
      nodeMean (fun _ => q) G S τ g (a :: l) := by
  rw [top, Finset.sum_congr rfl fun y hy => msg_actual hq n _ (hx.cons hy)]
  have h1 := artanh_nodeMean (J := fun _ => q) (G := G) (τ := τ) (g := g) h l
  simp only [hq] at h1
  rw [children_eq hx] at h1
  change Real.tanh (g a + shift (fun _ => q) G (a :: l) a + _) = _
  rw [← h1, Real.tanh_artanh]
  have := abs_lt.1 (abs_nodeMean_lt (J := fun _ => q) (G := G) (τ := τ) (g := g) h l)
  exact ⟨this.1, this.2⟩

theorem adm_actual (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hq0 : 0 ≤ q)
    (hq : Real.tanh q = (d : ℝ)⁻¹) (hg : ∀ v, |g v| ≤ r) : Adm G d r (actual G S τ g q) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hq' : Real.artanh (d : ℝ)⁻¹ = q := by rw [← hq, Real.artanh_tanh]
  refine ⟨fun x => ?_, fun x hx h2 => ?_⟩
  · change |Real.artanh (Real.tanh q * _)| ≤ _
    rw [hq]; exact abs_artanh_le hb0.le hb (abs_nodeMean_le _)
  · match x, hx, h2 with
    | w :: v :: p, hx, _ =>
      have h1 := (abs_shift_le (fun _ => q) (fun _ => (abs_of_nonneg hq0).le) hG hx.1
        (List.isChain_cons_cons.1 hx.2.1).1.symm).2
      rw [children_eq hx] at h1
      rw [hq', defi, add_comm]
      exact (abs_add_le _ _).trans (add_le_add (hg w) h1)

theorem phi_nodeMean_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hq0 : 0 ≤ q)
    (hq : Real.tanh q = (d : ℝ)⁻¹) (hg : ∀ v, |g v| ≤ r) (D : ℕ) {x : List V} (hx : IsNode G x) :
    phi (d : ℝ)⁻¹ (nodeMean (fun _ => q) G S τ g x) ≤ Gf G d r D S x := by
  cases x with
  | nil => exact absurd rfl hx.2.2
  | cons a l =>
    by_cases h : a ∈ S
    · rw [Gf_of_mem h, nodeMean_of_mem h, phi, spin_sq]; simp
    · rw [← tanh_top_actual hq D hx h]
      exact le_Gf hd h (adm_actual hd hG hq0 hq hg)

/-- **The influence bound by local factors.** -/
theorem influence_le {Δ : ℕ} (hΔ : 3 ≤ Δ) (hd : Δ = d + 1) (hG : G.maxDegree ≤ Δ) {u : V} (hu : u ∉ S)
    {a : V → ℝ} (ha : ∀ j, |a j| ≤ r) (D : ℕ) :
    ∑ j, |scov (critLaw Δ G S τ a) u j| ≤ svar (critLaw Δ G S τ a) u *
      ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
        ∑ x ∈ desc G m [u], ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i) := by
  have hd2 : 2 ≤ d := by omega
  have hdeg : ∀ v, G.degree v ≤ d + 1 := fun v => (G.degree_le_maxDegree v).trans (hd ▸ hG)
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd2
  have hq0 := betaC_nonneg hΔ
  have hq : Real.tanh (betaC Δ) = (d : ℝ)⁻¹ := by
    rw [tanh_betaC hΔ, hd]; push_cast; congr 1; ring
  have hv : 0 < svar (critLaw Δ G S τ a) u := by
    rw [svar_eq critLaw_isLaw]
    exact one_sub_sq_pos (abs_smean_lt_one (fun _ => betaC Δ) G τ a hu)
  have h0 : ∀ j, 0 ≤ scov (critLaw Δ G S τ a) u j := fun j =>
    (covariancePaths V (fun _ => betaC Δ) G (betaC Δ) (fun _ => ⟨hq0, le_rfl⟩) S τ a u j).1
  have h1 := sum_cov_div_var (J := fun _ => betaC Δ) (G := G) (τ := τ) (g := a) hu
  rw [← Finset.sum_div, div_eq_iff (by exact hv.ne')] at h1
  rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (h0 j), mul_comm]
  refine (le_of_eq h1).trans (mul_le_mul_of_nonneg_right ?_ hv.le)
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.mul_sum]
  have hsub : nodesIn G Sᶜ u m ⊆ desc G m [u] := by
    rw [desc_root]; exact Finset.filter_subset _ _
  have hnn : ∀ x ∈ desc G m [u], 0 ≤ ((d : ℝ)⁻¹) ^ m * ∏ i ∈ Icc 1 m, Gf G d r D S (pre x i) :=
    fun x _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Gf_nonneg hd2 S _)
  refine le_trans (Finset.sum_le_sum fun x hx => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hnn x hx)
  have hx' := hsub hx
  have hl := length_of_mem_level hx'
  have hn := isNode_of_mem_level hx'
  rw [pathProd_const, hq, show x.length - 1 = m by omega, prod_pre hl
    fun y => phi (d : ℝ)⁻¹ (nodeMean (fun _ => betaC Δ) G S τ a y)]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => ?_) fun i hi => ?_) (by positivity)
  · exact phi_nonneg hb0.le hb (abs_nodeMean_le _)
  · exact phi_nodeMean_le hd2 hdeg hq0 hq ha D
      (hn.pre (by have := (Finset.mem_Icc.1 hi).2; omega))

end CriticalMixing.IsingUpper.Influence
