import CriticalMixing.Ising.Upper.Recursion.Nodes
import CriticalMixing.Ising.Upper.LogPartition

/-!
# One step of the derivative formula

Differentiating the recursion at a node in the field at `x` expresses the covariance ratio at the node
through the ratios at its children.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The derivative of a message: `φ(y) = (1 - y²) / (1 - t² y²)`. -/
def phi (t y : ℝ) : ℝ := (1 - y ^ 2) / (1 - t ^ 2 * y ^ 2)

/-- The derivative factor at a nonroot node, `tanh J · φ(M)`. At the root it is one. -/
def nodeWeight (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) :
    List V → ℝ
  | w :: v :: p => Real.tanh (J s(v, w)) *
      phi (Real.tanh (J s(v, w))) (nodeMean J G S τ g (w :: v :: p))
  | _ => 1

/-- The product of the derivative factors over the nonroot nodes of a path. -/
def pathProd (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) :
    List V → ℝ
  | [] => 1
  | [_] => 1
  | w :: v :: p => nodeWeight J G S τ g (w :: v :: p) * pathProd J G S τ g (v :: p)

/-- The covariance of the current vertex of a node with `x`, in the law at that node. -/
def nodeCov (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ)
    (l : List V) (x : V) : ℝ :=
  match l with
  | [] => 0
  | v :: p => scov (pinLaw J (cut G p) S τ fun y => g y + shift J G (v :: p) y) v x

/-- The covariance divided by the variance of the current vertex. -/
def nodeRatio (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ)
    (l : List V) (x : V) : ℝ := nodeCov J G S τ g l x / (1 - nodeMean J G S τ g l ^ 2)

variable {J : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool} {g : V → ℝ}

theorem one_sub_sq_pos {m : ℝ} (h : |m| < 1) : 0 < 1 - m ^ 2 := by
  have := sq_lt_one_iff_abs_lt_one m |>.2 h; linarith

theorem hasDerivAt_artanh {y : ℝ} (hy : |y| < 1) : HasDerivAt Real.artanh (1 / (1 - y ^ 2)) y := by
  have h := abs_lt.1 hy
  have h1 : (0 : ℝ) < 1 + y := by linarith
  have h2 : (0 : ℝ) < 1 - y := by linarith
  have e : Real.artanh =ᶠ[nhds y] fun x => 1 / 2 * (Real.log (1 + x) - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
      Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have d1 := ((hasDerivAt_id y).const_add 1).log h1.ne'
  have d2 := ((hasDerivAt_id y).const_sub 1).log h2.ne'
  refine ((d1.sub d2).const_mul (1 / 2)).congr_deriv ?_
  have h3 := one_sub_sq_pos hy
  simp only [id]
  rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring]
  field_simp; ring

/-- The response of a mean to the field at `x`. -/
theorem hasDerivAt_smean (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool)
    (g : V → ℝ) (v x : V) :
    HasDerivAt (fun s => smean (pinLaw J G S τ fun y => g y + s * if y = x then 1 else 0) v)
      (scov (pinLaw J G S τ g) v x) 0 := by
  set p := pinLaw J G S τ g with hp
  have hl : IsLaw p := pinLaw_isLaw
  set a : V → ℝ := fun y => if y = x then 1 else 0 with ha
  have hlin : ∀ σ, lin a σ = spin (σ x) := fun σ => by simp [lin, ha, ite_mul]
  have e : (fun s => smean (pinLaw J G S τ fun y => g y + s * a y) v) = fun s =>
      (∑ σ, p σ * spin (σ v) * Real.exp (s * lin a σ)) / mgf p (lin a) s := by
    funext s
    rw [← tilt_pinLaw]
    unfold smean tilt; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have e0 : mgf p (lin a) 0 = 1 := by simp [mgf, hl.sum_eq_one]
  change HasDerivAt (fun s => smean (pinLaw J G S τ fun y => g y + s * a y) v) _ 0
  rw [e]
  refine ((hasDerivAt_moment p (lin a) (fun σ => spin (σ v)) 0).div (hasDerivAt_mgf p (lin a) 0)
    (by rw [e0]; exact one_ne_zero)).congr_deriv ?_
  rw [e0]
  simp only [zero_mul, Real.exp_zero, mul_one, one_pow, div_one, hlin]
  rfl

theorem hasDerivAt_nodeMean (v : V) (p : List V) (x : V) :
    HasDerivAt (fun s => nodeMean J G S τ (fun y => g y + s * if y = x then 1 else 0) (v :: p))
      (nodeCov J G S τ g (v :: p) x) 0 := by
  have h := hasDerivAt_smean J (cut G p) S τ (fun y => g y + shift J G (v :: p) y) v x
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [nodeMean]
  congr 2
  funext y; ring

/-- The covariance with a pinned spin vanishes. -/
theorem scov_of_mem (J : Sym2 V → ℝ) (G : SimpleGraph V) (τ : V → Bool) (g : V → ℝ) {v : V}
    (hv : v ∈ S) (x : V) : scov (pinLaw J G S τ g) v x = 0 := by
  have h0 : ∀ σ, ¬ Agree S σ τ → pinLaw J G S τ g σ = 0 := fun _ h => pinLaw_eq_zero h
  unfold scov
  rw [smean_of_mem pinLaw_isLaw h0 hv, sub_eq_zero]
  unfold smean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : Agree S σ τ
  · rw [h v hv]; ring
  · simp [h0 σ h]

theorem nodeCov_eq (l : List V) (x : V) : nodeCov J G S τ g l x =
    (1 - nodeMean J G S τ g l ^ 2) * nodeRatio J G S τ g l x := by
  cases l with
  | nil => simp [nodeCov, nodeRatio]
  | cons v p =>
    by_cases hv : v ∈ S
    · have : nodeCov J G S τ g (v :: p) x = 0 := scov_of_mem J _ τ _ hv x
      rw [nodeRatio, this]; simp
    · exact (mul_div_cancel₀ _ (one_sub_sq_pos (abs_nodeMean_lt hv p)).ne').symm

/-- The factor vanishes at a pinned node. -/
theorem nodeWeight_of_mem {w v : V} (hw : w ∈ S) (p : List V) :
    nodeWeight J G S τ g (w :: v :: p) = 0 := by
  rw [nodeWeight, nodeMean_of_mem hw, phi, spin_sq]; simp

set_option maxHeartbeats 800000 in
/-- **One step of the derivative formula**, at a free node. -/
theorem nodeRatio_step {v : V} (hv : v ∉ S) (p : List V) (x : V) :
    nodeRatio J G S τ g (v :: p) x = (if v = x then 1 else 0) +
      ∑ w ∈ children G (v :: p) with w ∉ S,
        nodeWeight J G S τ g (w :: v :: p) * nodeRatio J G S τ g (w :: v :: p) x := by
  set δ : V → ℝ := fun y => if y = x then 1 else 0 with hδ
  have e0 : (fun y => g y + 0 * δ y) = g := by funext y; ring
  have hm : ∀ w p', HasDerivAt (fun s => nodeMean J G S τ (fun y => g y + s * δ y) (w :: p'))
      (nodeCov J G S τ g (w :: p') x) 0 := fun w p' => hasDerivAt_nodeMean w p' x
  -- the left side of the recursion
  have hL : HasDerivAt
      (fun s => Real.artanh (nodeMean J G S τ (fun y => g y + s * δ y) (v :: p)))
      (nodeRatio J G S τ g (v :: p) x) 0 := by
    refine (HasDerivAt.comp (0 : ℝ) (h₂ := Real.artanh)
      (hasDerivAt_artanh (abs_nodeMean_lt hv p)) (hm v p)).congr_deriv ?_
    simp only [e0]
    rw [nodeRatio]; ring
  -- the messages
  have hR : HasDerivAt (fun s => (g v + s * δ v) + shift J G (v :: p) v +
      ∑ w ∈ children G (v :: p), Real.artanh (Real.tanh (J s(v, w)) *
        nodeMean J G S τ (fun y => g y + s * δ y) (w :: v :: p)))
      (δ v + ∑ w ∈ children G (v :: p),
        nodeWeight J G S τ g (w :: v :: p) * nodeRatio J G S τ g (w :: v :: p) x) 0 := by
    refine HasDerivAt.add
      (g := fun s => ∑ w ∈ children G (v :: p), Real.artanh (Real.tanh (J s(v, w)) *
        nodeMean J G S τ (fun y => g y + s * δ y) (w :: v :: p)))
      ?_ (HasDerivAt.fun_sum
        (A := fun w s => Real.artanh (Real.tanh (J s(v, w)) *
          nodeMean J G S τ (fun y => g y + s * δ y) (w :: v :: p)))
        (A' := fun w => nodeWeight J G S τ g (w :: v :: p) * nodeRatio J G S τ g (w :: v :: p) x)
        fun w _ => ?_)
    · exact ((((hasDerivAt_id (0 : ℝ)).mul_const (δ v)).const_add (g v)).add_const _).congr_deriv
        (by simp)
    · have h1 := (hm w (v :: p)).const_mul (Real.tanh (J s(v, w)))
      have h2 := hasDerivAt_artanh (abs_tanh_mul_lt (c := J s(v, w)) (abs_nodeMean_le (J := J)
        (G := G) (S := S) (τ := τ) (g := fun y => g y + 0 * δ y) (w :: v :: p)))
      refine (HasDerivAt.comp (0 : ℝ) (h₂ := Real.artanh)
        (h := fun s => Real.tanh (J s(v, w)) *
          nodeMean J G S τ (fun y => g y + s * δ y) (w :: v :: p)) h2 h1).congr_deriv ?_
      simp only [e0]
      rw [nodeCov_eq, nodeWeight, phi, mul_pow]
      ring
  have hrec : (fun s => Real.artanh (nodeMean J G S τ (fun y => g y + s * δ y) (v :: p))) =
      fun s => (g v + s * δ v) + shift J G (v :: p) v +
      ∑ w ∈ children G (v :: p), Real.artanh (Real.tanh (J s(v, w)) *
        nodeMean J G S τ (fun y => g y + s * δ y) (w :: v :: p)) :=
    funext fun s => artanh_nodeMean hv p
  rw [hrec] at hL
  rw [hL.unique hR, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w ∈ S
  · rw [ite_eq_right (not_not.2 h), nodeWeight_of_mem h, zero_mul]
  · rw [ite_eq_left h]

end CriticalMixing.IsingUpper
