import CriticalMixing.Ising.Upper.Influence.SinglePin

/-!
# The local factor `G_x(S)` (Step 1)

`Gf G d r D S x` is zero if the current vertex of `x` is pinned, and otherwise the supremum of the derivative factor
at `x` over all admissible choices in the subtree of depth `D + 1`. It depends on the pinned set only.

* `le_Gf`: it dominates the factor of every admissible choice.
* `Gf_sens`: the effect of changing the pinned set.
* `Gf_single`: the value for a single pin.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {r : ℝ} {D : ℕ}

/-- The largest derivative factor at a node over all admissible choices, for a given pinned set. -/
def Gf (G : SimpleGraph V) (d : ℕ) (r : ℝ) (D : ℕ) (S : Finset V) : List V → ℝ
  | [] => 0
  | a :: l => if a ∈ S then 0 else
      ⨆ c : {c : Choice V // Adm G d r c}, phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ S c.1 D (a :: l)))

theorem Gf_of_mem {S : Finset V} {a : V} {l : List V} (h : a ∈ S) : Gf G d r D S (a :: l) = 0 := by
  rw [Gf, ite_eq_left h]

theorem Gf_of_notMem {S : Finset V} {a : V} {l : List V} (h : a ∉ S) : Gf G d r D S (a :: l) =
    ⨆ c : {c : Choice V // Adm G d r c},
      phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ S c.1 D (a :: l))) := by rw [Gf, ite_eq_right h]

theorem factor_mem (hd : 2 ≤ d) (v : ℝ) :
    0 ≤ phi (d : ℝ)⁻¹ (Real.tanh v) ∧ phi (d : ℝ)⁻¹ (Real.tanh v) ≤ 1 := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  exact ⟨phi_nonneg hb0.le hb (Real.abs_tanh_lt_one v).le, phi_le_one hb0.le hb (Real.abs_tanh_lt_one v).le⟩

theorem Gf_nonneg (hd : 2 ≤ d) (S : Finset V) (x : List V) : 0 ≤ Gf G d r D S x := by
  cases x with
  | nil => exact le_rfl
  | cons a l =>
    by_cases h : a ∈ S
    · rw [Gf_of_mem h]
    · rw [Gf_of_notMem h]; exact Real.iSup_nonneg fun c => (factor_mem hd _).1

theorem Gf_le_one (hd : 2 ≤ d) (S : Finset V) (x : List V) : Gf G d r D S x ≤ 1 := by
  cases x with
  | nil => exact zero_le_one
  | cons a l =>
    by_cases h : a ∈ S
    · rw [Gf_of_mem h]; exact zero_le_one
    · rw [Gf_of_notMem h]; exact Real.iSup_le (fun c => (factor_mem hd _).2) zero_le_one

/-- The local factor dominates the factor of every admissible choice. -/
theorem le_Gf (hd : 2 ≤ d) {S : Finset V} {a : V} {l : List V} (h : a ∉ S) {c : Choice V}
    (hc : Adm G d r c) :
    phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ S c D (a :: l))) ≤ Gf G d r D S (a :: l) := by
  rw [Gf_of_notMem h]
  exact le_ciSup (f := fun c : {c : Choice V // Adm G d r c} =>
    phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ S c.1 D (a :: l))))
    ⟨1, by rintro _ ⟨c, rfl⟩; exact (factor_mem hd _).2⟩ ⟨c, hc⟩

theorem acc_chg_nonneg (S S' : Finset V) (n : ℕ) (x : List V) :
    0 ≤ acc G (d : ℝ)⁻¹ n (chg S S') x :=
  acc_nonneg (by positivity) fun _ _ _ => chg_nonneg _ _ _

theorem chg_comm (S S' : Finset V) : chg S S' = chg S' S := by
  funext x
  cases x with
  | nil => rfl
  | cons a l => simp only [chg, iff_comm]

theorem Gf_sens_aux (hd : 2 ≤ d) (S S' : Finset V) (x : List V) :
    Gf G d r D S x ≤ Gf G d r D S' x + 16 * acc G (d : ℝ)⁻¹ (D + 1) (chg S S') x := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have h0 := acc_chg_nonneg (G := G) (d := d) S S' (D + 1) x
  cases x with
  | nil => simp only [Gf, zero_add]; linarith
  | cons a l =>
    by_cases h : a ∈ S
    · rw [Gf_of_mem h]
      linarith [Gf_nonneg (G := G) (r := r) (D := D) hd S' (a :: l)]
    by_cases h' : a ∈ S'
    · have h1 : 1 ≤ acc G (d : ℝ)⁻¹ (D + 1) (chg S S') (a :: l) := by
        rw [acc_succ, show chg S S' (a :: l) = 1 by simp [chg, h, h']]
        have := mul_nonneg hb0.le (Finset.sum_nonneg fun c (_ : c ∈ ch G (a :: l)) =>
          acc_chg_nonneg (G := G) (d := d) S S' D (c :: a :: l))
        linarith
      linarith [Gf_le_one (G := G) (r := r) (D := D) hd S (a :: l),
        Gf_nonneg (G := G) (r := r) (D := D) hd S' (a :: l)]
    · rw [Gf_of_notMem h]
      refine Real.iSup_le (fun c => ?_)
        (by linarith [Gf_nonneg (G := G) (r := r) (D := D) hd S' (a :: l)])
      have h1 := le_Gf (D := D) (l := l) hd h' c.2
      have h2 := phi_lip hb0.le hb
        (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ S c.1 D (a :: l))).le
        (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ S' c.1 D (a :: l))).le
      have h3 := tanh_lip (top G (d : ℝ)⁻¹ S c.1 D (a :: l)) (top G (d : ℝ)⁻¹ S' c.1 D (a :: l))
      have h4 := top_sens (G := G) hd S S' c.1 D (a :: l)
      have h5 := (abs_le.1 h2).2
      linarith

/-- **Sensitivity** of the local factor to the pinned set. -/
theorem Gf_sens (hd : 2 ≤ d) (S S' : Finset V) (x : List V) :
    |Gf G d r D S x - Gf G d r D S' x| ≤ 16 * acc G (d : ℝ)⁻¹ (D + 1) (chg S S') x := by
  have h1 := Gf_sens_aux (G := G) (r := r) (D := D) hd S S' x
  have h2 := Gf_sens_aux (G := G) (r := r) (D := D) hd S' S x
  rw [chg_comm S' S] at h2
  rw [abs_le]; constructor <;> linarith

/-- **One pin**, for the local factor. -/
theorem Gf_single (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hr : 0 ≤ r) {l : ℕ} (h1 : 1 ≤ l)
    (hl : l ≤ D) {x t : List V} {z : V} (hx : IsNode G x) (h2 : 2 ≤ x.length)
    (hcl : Clean d G l x) (hy : z :: t ∈ desc G l x) {e : ℝ} (he0 : 0 ≤ e) (he : 32 ≤ e ^ 2 * D) :
    Gf G d r D {z} x ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) +
      4 * (e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (D + 1) (defi d G) x + r * (D + 1)) +
        4 * d ^ l * acc G (d : ℝ)⁻¹ (l + D + 1) (defi d G) x) := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  have hphi : 0 ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) := phi_nonneg hb0.le hb
    (by rw [abs_of_nonneg hp0]; exact pow_le_one₀ hb0.le (by linarith))
  have h3 := mul_nonneg (artanh_inv_nonneg hd) (acc_defi_nonneg hG (D + 1) hx h2)
  have h4 : 0 ≤ r * ((D : ℝ) + 1) := by positivity
  have h5 := mul_nonneg (by positivity : 0 ≤ 4 * (d : ℝ) ^ l)
    (acc_defi_nonneg hG (l + D + 1) hx h2)
  have hR : 0 ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) +
      4 * (e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (D + 1) (defi d G) x + r * (D + 1)) +
        4 * d ^ l * acc G (d : ℝ)⁻¹ (l + D + 1) (defi d G) x) := by
    linarith
  match x, hx, h2, hcl, hy, hR with
  | a :: s, hx, h2, hcl, hy, hR =>
    by_cases h : a ∈ ({z} : Finset V)
    · rw [Gf_of_mem h]; exact hR
    · rw [Gf_of_notMem h]
      exact Real.iSup_le (fun c => phi_top_single hd hG hr c.2 h1 hl hx h2 hcl hy he0 he) hR

end CriticalMixing.IsingUpper.Influence
