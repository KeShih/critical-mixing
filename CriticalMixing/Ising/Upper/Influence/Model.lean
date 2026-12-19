import CriticalMixing.Ising.Upper.Influence.Local
import CriticalMixing.Ising.Upper.Recursion.Covariance
import CriticalMixing.Ising.Upper.Recursion.MeanResponse

/-!
# The influence of a free site in terms of the local factors

`influence_le`: for all pin values and all fields of size at most `r`, the sum of the absolute covariances with a free site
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

variable [Interaction]

/-- A sign for each copy, alternating by depth for negative coupling. -/
def orient (x : List V) : ℝ := signJ ^ x.length

theorem orient_cons (a : V) (x : List V) : orient (a :: x) = orient x * signJ := by
  rw [orient, orient, List.length_cons, pow_succ]

theorem abs_orient (x : List V) : |orient x| = 1 := by rw [orient, abs_pow, abs_signJ, one_pow]

theorem orient_cases (x : List V) : orient x = 1 ∨ orient x = -1 :=
  (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (abs_orient x)

theorem tanh_orient (x : List V) (t : ℝ) : Real.tanh (orient x * t) = orient x * Real.tanh t := by
  rcases orient_cases x with h | h <;> simp [h, Real.tanh_neg]

theorem artanh_orient (x : List V) (t : ℝ) :
    Real.artanh (orient x * t) = orient x * Real.artanh t := by
  rcases orient_cases x with h | h <;> simp [h, artanh_negate]

theorem artanh_signed (t : ℝ) : Real.artanh (signJ * t) = signJ * Real.artanh t := by
  rcases signJ_cases with h | h <;> simp [h, artanh_negate]

/-- After the depth-dependent spin flip the messages have positive coupling. -/
def actual (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) (q : ℝ) : Choice V where
  bd x := orient x * Real.artanh (Real.tanh q * nodeMean (fun _ => signJ * q) G S τ g x)
  sg
    | [] => false
    | a :: l => if orient (a :: l) = 1 then τ a else !τ a
  fld
    | [] => 0
    | a :: l => orient (a :: l) * (g a + shift (fun _ => signJ * q) G (a :: l) a)

theorem top_step (hq : Real.tanh q = (d : ℝ)⁻¹) (n : ℕ) {a : V} {l : List V}
    (hx : IsNode G (a :: l)) (h : a ∉ S)
    (ih : ∀ y ∈ ch G (a :: l), msg G (d : ℝ)⁻¹ S (actual G S τ g q) n (y :: a :: l) =
      orient (y :: a :: l) * Real.artanh ((d : ℝ)⁻¹ *
        nodeMean (fun _ => signJ * q) G S τ g (y :: a :: l))) :
    Real.tanh (top G (d : ℝ)⁻¹ S (actual G S τ g q) n (a :: l)) =
      orient (a :: l) * nodeMean (fun _ => signJ * q) G S τ g (a :: l) := by
  have ht : top G (d : ℝ)⁻¹ S (actual G S τ g q) n (a :: l) = orient (a :: l) *
      Real.artanh (nodeMean (fun _ => signJ * q) G S τ g (a :: l)) := by
    rw [top, artanh_nodeMean h, children_eq hx, mul_add, Finset.mul_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun y hy => ?_)
    rw [ih y hy, orient_cons, tanh_signed, hq, mul_assoc signJ, artanh_signed, mul_assoc]
  rw [ht, tanh_orient, Real.tanh_artanh]
  exact abs_lt.mp (abs_nodeMean_lt h l)

theorem msg_actual (hq : Real.tanh q = (d : ℝ)⁻¹) (n : ℕ) : ∀ x, IsNode G x →
    msg G (d : ℝ)⁻¹ S (actual G S τ g q) n x =
      orient x * Real.artanh ((d : ℝ)⁻¹ * nodeMean (fun _ => signJ * q) G S τ g x) := by
  induction n with
  | zero => intro x _; simp only [msg, actual, hq]
  | succ n ih =>
    intro x hx
    cases x with
    | nil => exact absurd rfl hx.2.2
    | cons a l =>
      by_cases h : a ∈ S
      · rw [msg_of_mem _ n h, nodeMean_of_mem h]
        change spin (if orient (a :: l) = 1 then τ a else !τ a) * _ = _
        rcases orient_cases (a :: l) with he | he <;>
          cases τ a <;> norm_num [he, spin, artanh_negate]
      · rw [msg_of_notMem _ n h, msgf, top_step hq n hx h (fun y hy => ih _ (hx.cons hy)),
          mul_left_comm, artanh_orient]

theorem tanh_top_actual (hq : Real.tanh q = (d : ℝ)⁻¹) (n : ℕ) {a : V} {l : List V}
    (hx : IsNode G (a :: l)) (h : a ∉ S) :
    Real.tanh (top G (d : ℝ)⁻¹ S (actual G S τ g q) n (a :: l)) =
      orient (a :: l) * nodeMean (fun _ => signJ * q) G S τ g (a :: l) :=
  top_step hq n hx h fun _ hy => msg_actual hq n _ (hx.cons hy)

theorem adm_actual (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hq0 : 0 ≤ q)
    (hq : Real.tanh q = (d : ℝ)⁻¹) (hg : ∀ v, |g v| ≤ r) : Adm G d r (actual G S τ g q) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hq' : Real.artanh (d : ℝ)⁻¹ = q := by rw [← hq, Real.artanh_tanh]
  refine ⟨fun x => ?_, fun x hx h2 => ?_⟩
  · change |orient x * Real.artanh (Real.tanh q * _)| ≤ _
    rw [abs_mul, abs_orient, one_mul, hq]; exact abs_artanh_le hb0.le hb (abs_nodeMean_le _)
  · match x, hx, h2 with
    | w :: v :: p, hx, _ =>
      have h1 := (abs_shift_le (fun _ => signJ * q) (fun _ => by rw [abs_mul, abs_signJ, one_mul, abs_of_nonneg hq0]) hG hx.1
        (List.isChain_cons_cons.1 hx.2.1).1.symm).2
      rw [children_eq hx] at h1
      change |orient (w :: v :: p) * (g w + _)| ≤ _
      rw [abs_mul, abs_orient, one_mul, hq', defi, add_comm _ r]
      exact (abs_add_le _ _).trans (add_le_add (hg w) h1)

theorem phi_nodeMean_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hq0 : 0 ≤ q)
    (hq : Real.tanh q = (d : ℝ)⁻¹) (hg : ∀ v, |g v| ≤ r) (D : ℕ) {x : List V} (hx : IsNode G x) :
    phi (d : ℝ)⁻¹ (nodeMean (fun _ => signJ * q) G S τ g x) ≤ Gf G d r D S x := by
  cases x with
  | nil => exact absurd rfl hx.2.2
  | cons a l =>
    by_cases h : a ∈ S
    · rw [Gf_of_mem h, nodeMean_of_mem h, phi, spin_sq]; simp
    · have h1 := le_Gf (D := D) (l := l) hd h (adm_actual (S := S) (τ := τ) hd hG hq0 hq hg)
      rw [tanh_top_actual hq D hx h] at h1
      rcases orient_cases (a :: l) with he | he <;> simpa [he, phi_neg] using h1

theorem abs_pathProd_signed (hq : Real.tanh q = (d : ℝ)⁻¹) (x : List V) :
    |pathProd (fun _ => signJ * q) G S τ g x| =
      ((d : ℝ)⁻¹) ^ (x.length - 1) *
        ∏ i ∈ range (x.length - 1), phi (d : ℝ)⁻¹
          (nodeMean (fun _ => signJ * q) G S τ g (x.drop i)) := by
  rw [pathProd_const, abs_mul, abs_pow, tanh_signed, hq, abs_mul, abs_signJ, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹), Finset.abs_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have ht : |(d : ℝ)⁻¹| < 1 := by rw [← hq]; exact Real.abs_tanh_lt_one _
  have hphi := (phi_mem ht (abs_nodeMean_le (J := fun _ => signJ * q) (G := G)
    (S := S) (τ := τ) (g := g) (x.drop i))).1
  rw [show ∀ y : ℝ, phi (signJ * (d : ℝ)⁻¹) y = phi (d : ℝ)⁻¹ y from by
    intro y; rw [phi, phi, mul_pow, signJ_sq, one_mul], abs_of_nonneg hphi]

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
    exact one_sub_sq_pos (abs_smean_lt_one (fun _ => signJ * betaC Δ) G τ a hu)
  have h1 := sum_abs_cov_div_var (J := fun _ => signJ * betaC Δ) (G := G) (τ := τ) (g := a) hu
  change 0 < svar (pinLaw (fun _ => signJ * betaC Δ) G S τ a) u at hv
  simp only [abs_div, abs_of_pos hv] at h1
  rw [← Finset.sum_div, div_le_iff₀ hv] at h1
  rw [mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hv.le)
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
  rw [abs_pathProd_signed hq, show x.length - 1 = m by omega, prod_pre hl
    fun y => phi (d : ℝ)⁻¹ (nodeMean (fun _ => signJ * betaC Δ) G S τ a y)]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_) (by positivity)
  · exact phi_nonneg hb0.le hb (abs_nodeMean_le _)
  · exact phi_nodeMean_le hd2 hdeg hq0 hq ha D
      (hn.pre (by have := (Finset.mem_Icc.1 hi).2; omega))

end CriticalMixing.IsingUpper.Influence
