import CriticalMixing.Ising.Upper.Recursion.Covariance
import CriticalMixing.Ising.Upper.Cost.Edge
import CriticalMixing.Ising.Upper.Cost.Norm

/-!
# Removing the couplings one observation at a time

`Controls G S τ J U` says that for every field and every input `ξ` the mean discrepancies with respect to
the law with couplings `J` are bounded by `U` applied to the square roots of the single-site entropies.
For `J = 0` the reference law is a product and `U` is the identity on the free sites. One observation
multiplies `U` by `1 + γ K H` from the left, where `K` is the path kernel and `H` the incidence matrix of
the edge. The single-site entropies do not increase, so no record of the observed signs is needed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function Matrix

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The matrix `h hᵀ` with `h` the indicator of the two ends of the edge `e`. -/
def inc (e : Sym2 V) : Matrix V V ℝ := fun i j =>
  (if i ∈ e then 1 else 0) * if j ∈ e then 1 else 0

/-- The path kernel as a matrix. -/
def kmat (G : SimpleGraph V) (s : ℝ) (F : Finset V) : Matrix V V ℝ :=
  fun i j => pathKernel G s F (Fintype.card V) i j

/-- The identity on the free sites. -/
def diagF (F : Finset V) : Matrix V V ℝ := fun i j => if i = j then if i ∈ F then 1 else 0 else 0

/-- The data of one observation: `s` bounds the hyperbolic tangents of the couplings, `γ` is the factor
in the comparison, `e` is the edge. -/
structure Step (V : Type) where
  s : ℝ
  γ : ℝ
  e : Sym2 V

/-- The comparison matrix of one observation, without the identity. -/
def Step.mat (G : SimpleGraph V) (F : Finset V) (p : Step V) : Matrix V V ℝ :=
  p.γ • (kmat G p.s F * inc p.e)

/-- The product of the comparison matrices. -/
def chain (A : Step V → Matrix V V ℝ) (D : Matrix V V ℝ) (L : List (Step V)) : Matrix V V ℝ :=
  L.foldr (fun p U => U + A p * U) D

theorem chain_append (A : Step V → Matrix V V ℝ) (D : Matrix V V ℝ) (L L' : List (Step V)) :
    chain A D (L ++ L') = chain A (chain A D L') L := by
  simp [chain, List.foldr_append]

theorem chain_cons (A : Step V → Matrix V V ℝ) (D : Matrix V V ℝ) (p : Step V) (L : List (Step V)) :
    chain A D (p :: L) = chain A D L + A p * chain A D L := rfl

theorem chain_eq_prod (A : Step V → Matrix V V ℝ) (D : Matrix V V ℝ) (L : List (Step V)) :
    chain A D L = ((L.map A).map (1 + ·)).prod * D := by
  induction L with
  | nil => simp [chain]
  | cons p L ih => rw [chain_cons, ih]; simp [add_mul, Matrix.mul_assoc]

theorem inc_nonneg (e : Sym2 V) : Nonneg (inc e) := fun i j => by
  unfold inc; split_ifs <;> norm_num

theorem pathKernel_nonneg (G : SimpleGraph V) {s : ℝ} (hs : 0 ≤ s) (F : Finset V) (N : ℕ) (x z : V) :
    0 ≤ pathKernel G s F N x z := Finset.sum_nonneg fun _ _ => by positivity

theorem Step.mat_nonneg (G : SimpleGraph V) (F : Finset V) {p : Step V} (hs : 0 ≤ p.s)
    (hγ : 0 ≤ p.γ) : Nonneg (p.mat G F) :=
  Nonneg.smul hγ (Nonneg.mul (fun _ _ => pathKernel_nonneg G hs F _ _ _) (inc_nonneg _))

theorem diagF_nonneg (F : Finset V) : Nonneg (diagF F) := fun i j => by
  unfold diagF; split_ifs <;> norm_num

theorem chain_nonneg {A : Step V → Matrix V V ℝ} {D : Matrix V V ℝ} (hD : Nonneg D)
    {L : List (Step V)} (h : ∀ p ∈ L, Nonneg (A p)) : Nonneg (chain A D L) := by
  induction L with
  | nil => exact hD
  | cons p L ih =>
    have := ih fun q hq => h q (by simp [hq])
    rw [chain_cons]
    exact this.add ((h p (by simp)).mul this)

/-- The sum over the two ends of an edge. -/
theorem sum_mem_edge {u v : V} (huv : u ≠ v) (f : V → ℝ) :
    ∑ j, (if j ∈ s(u, v) then 1 else 0) * f j = f u + f v := by
  have : ∀ j, (if j ∈ s(u, v) then (1 : ℝ) else 0) * f j =
      (if j = u then f j else 0) + if j = v then f j else 0 := fun j => by
    by_cases h1 : j = u
    · subst h1; simp [huv]
    · by_cases h2 : j = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

/-- The comparison matrix applied to a vector. -/
theorem mat_apply (G : SimpleGraph V) (F : Finset V) (s γ : ℝ) {u v : V} (huv : u ≠ v)
    (y : V → ℝ) (i : V) : ∑ j, Step.mat G F ⟨s, γ, s(u, v)⟩ i j * y j =
      γ * (kmat G s F i u + kmat G s F i v) * (y u + y v) := by
  have e : ∀ j, Step.mat G F ⟨s, γ, s(u, v)⟩ i j =
      γ * (kmat G s F i u + kmat G s F i v) * if j ∈ s(u, v) then 1 else 0 := fun j => by
    simp only [Step.mat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, inc]
    rw [mul_assoc, ← sum_mem_edge huv (fun k => kmat G s F i k), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_mem_edge huv]

section Controls

variable {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}

/-- The discrepancies for the couplings `J` are bounded by `U` applied to the single-site costs. -/
def Controls (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (J : Sym2 V → ℝ)
    (U : Matrix V V ℝ) : Prop :=
  ∀ (g : V → ℝ) (ξ : (V → Bool) → ℝ), (∀ σ, 0 ≤ ξ σ) → (∀ σ, ¬ Agree S σ τ → ξ σ = 0) → ∀ i,
    |dev ξ (pinLaw J G S τ g) i| ≤
      ∑ j, U i j * (2 * √((∑ σ, ξ σ) * siteEnt (pinWeight J G S τ g) ξ j))

theorem upd_zero_mean {g : V → ℝ} {ξ : (V → Bool) → ℝ}
    (hs : ∀ σ, ¬ Agree S σ τ → ξ σ = 0) {i : V} (hi : i ∉ S) :
    ∑ σ, upd (pinWeight (fun _ => 0) G S τ g) i ξ σ * spin (σ i) =
      (Real.exp (g i) - Real.exp (-g i)) / (Real.exp (g i) + Real.exp (-g i)) * ∑ σ, ξ σ := by
  set w := pinWeight (fun _ => 0) G S τ g with hw
  have e1 : ∀ σ, upd w i ξ σ * spin (σ i) =
      ∑ b, ξ (update σ i b) * (w σ / ∑ b, w (update σ i b)) * spin (σ i) := fun σ => by
    rw [upd, Finset.sum_mul, Finset.sum_mul]
  simp_rw [e1]
  rw [sum_update_swap i (fun σ σ' => ξ σ' * (w σ / ∑ b, w (update σ i b)) * spin (σ i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : Agree S σ τ
  swap
  · simp [hs σ h]
  have hag : ∀ b, Agree S (update σ i b) τ := fun b v hv => by
    rw [update_of_ne (by rintro rfl; exact hi hv)]; exact h v hv
  set k := Real.exp (∑ v ∈ univ.erase i, g v * spin (σ v)) with hk
  have hk0 : 0 < k := Real.exp_pos _
  have e2 : ∀ b, w (update σ i b) = k * Real.exp (g i * spin b) := fun b => by
    simp only [hw, pinWeight]
    rw [if_pos (hag b), ← Real.exp_add]
    congr 1
    have : energy (fun _ => 0) G (update σ i b) = 0 := by simp [energy]
    rw [this, zero_add, ← Finset.sum_erase_add _ _ (mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun v hv => by rw [update_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [update_idem, update_self, e2, Fintype.sum_bool, spin, if_true, Bool.false_eq_true,
    if_false, mul_one, mul_neg]
  have h1 := Real.exp_pos (g i)
  have h2 := Real.exp_pos (-g i)
  field_simp
  ring

/-- **The product law.** Without couplings the discrepancy at a site is bounded by its own cost. -/
theorem controls_zero : Controls G S τ (fun _ => 0) (diagF Sᶜ) := by
  intro g ξ hξ hs i
  set w := pinWeight (fun _ => 0) G S τ g with hw
  set π := pinLaw (fun _ => 0) G S τ g with hπ
  have hl : IsLaw π := pinLaw_isLaw
  have hw0 : IsWeight w := pinWeight_isWeight
  have hws : ∀ σ, w σ = 0 → ξ σ = 0 := fun σ h => hs σ fun h' => (pinWeight_pos h').ne' h
  by_cases hi : i ∈ S
  · have : dev ξ π i = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h : Agree S σ τ
      · rw [smean_of_mem hl (fun σ h => pinLaw_eq_zero h) hi, h i hi, sub_self, mul_zero]
      · rw [hs σ h, zero_mul]
    rw [this, abs_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (diagF_nonneg _ _ _) (by positivity)
  have e0 : ∑ j, diagF Sᶜ i j * (2 * √((∑ σ, ξ σ) * siteEnt w ξ j)) =
      2 * √((∑ σ, ξ σ) * siteEnt w ξ i) := by
    simp [diagF, hi]
  rw [e0]
  have hinv : upd w i π = π := by
    funext σ
    by_cases h : w σ = 0
    · simp [upd, h, hπ, pinLaw, gibbs, ← hw]
    · have hp := fiber_pos hw0.nonneg i h
      have hZ := hw0.pos
      simp only [upd, hπ, pinLaw, gibbs, ← hw]
      rw [← Finset.sum_div]; field_simp
  have m1 := upd_zero_mean (G := G) (g := g) (ξ := π) (fun σ h => pinLaw_eq_zero h) hi
  have m2 := upd_zero_mean (G := G) (g := g) hs hi
  rw [← hw, hinv, hl.sum_eq_one, mul_one] at m1
  rw [← hw, ← m1] at m2
  have hd : dev ξ π i = ∑ σ, (ξ σ - upd w i ξ σ) * spin (σ i) := by
    simp only [sub_mul, Finset.sum_sub_distrib, m2, dev, mul_sub, ← Finset.sum_mul]
    rw [mul_comm (∑ σ, ξ σ)]; rfl
  have hle : |dev ξ π i| ≤ ∑ σ, |ξ σ - upd w i ξ σ| := by
    rw [hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp_rw [abs_mul, abs_spin, mul_one]
  have hp := sum_abs_sub_upd hw0 hξ hws i
  refine hle.trans ?_
  have e4 : 2 * √((∑ σ, ξ σ) * siteEnt w ξ i) = √(4 * ((∑ σ, ξ σ) * siteEnt w ξ i)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num)]
  rw [e4]
  exact Real.le_sqrt_of_sq_le hp

/-- The loss of coupling `l` is realized by `t = √(1 - exp (-4 l))`. -/
theorem exists_obs {l : ℝ} (hl : 0 ≤ l) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ lam t = l ∧
    (t / 2) ^ 2 / (1 - t ^ 2) = (Real.exp (4 * l) - 1) / 4 := by
  have h1 : Real.exp (-(4 * l)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-(4 * l))
  have h3 : √(1 - Real.exp (-(4 * l))) ^ 2 = 1 - Real.exp (-(4 * l)) := Real.sq_sqrt (by linarith)
  refine ⟨√(1 - Real.exp (-(4 * l))), Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]; linarith
  · rw [lam, h3, sub_sub_cancel, Real.log_exp]; ring
  · rw [div_pow, h3, sub_sub_cancel, Real.exp_neg]
    have := Real.exp_pos (4 * l)
    field_simp; ring

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
  exact div_nonneg (by linarith) (Real.cosh_pos x).le

/-- **One observation** multiplies the bound by `1 + γ K H`. -/
theorem controls_edge {J J' : Sym2 V → ℝ} {q l : ℝ} {u v : V}
    (hl : 0 ≤ l) (huv : G.Adj u v) (hJ : ∀ e, 0 ≤ J e ∧ J e ≤ q)
    (h1 : ∀ e, e ≠ s(u, v) → J' e = J e) (h2 : J' s(u, v) = J s(u, v) - l) {U : Matrix V V ℝ}
    (hU0 : Nonneg U) (hU : Controls G S τ J' U) :
    Controls G S τ J (U + Step.mat G Sᶜ ⟨Real.tanh q, (Real.exp (4 * l) - 1) / 4, s(u, v)⟩ * U) := by
  intro g ξ hξ hs i
  obtain ⟨t, t0, t1, ht, hγ⟩ := exists_obs hl
  rw [← ht] at h2
  set γ := (Real.exp (4 * l) - 1) / 4 with hγdef
  have hγ0 : 0 ≤ γ := by
    have := Real.one_le_exp (by positivity : 0 ≤ 4 * l)
    rw [hγdef]; linarith
  set A := Step.mat G Sᶜ ⟨Real.tanh q, γ, s(u, v)⟩ with hA
  set w := pinWeight J G S τ g with hw
  have hw0 : IsWeight w := pinWeight_isWeight
  have hws : ∀ σ, w σ = 0 → ξ σ = 0 := fun σ h => hs σ fun h' => (pinWeight_pos h').ne' h
  have cov := fun a b => covariancePaths V J G q hJ S τ g a b
  set n := ∑ σ, ξ σ with hn
  let ξ' : Bool → (V → Bool) → ℝ := fun y σ => obs t u v y σ * ξ σ
  let π' : Bool → (V → Bool) → ℝ := fun y => pinLaw J' G S τ (obsField t u v g y)
  let Y : Bool → V → ℝ := fun y j =>
    2 * √((∑ σ, ξ' y σ) * siteEnt (pinWeight J' G S τ (obsField t u v g y)) (ξ' y) j)
  have hξ' : ∀ y σ, 0 ≤ ξ' y σ := fun y σ => mul_nonneg (obs_nonneg t0 t1 u v y σ) (hξ σ)
  have hdev : ∀ y j, |dev (ξ' y) (π' y) j| ≤ ∑ k, U j k * Y y k := fun y j =>
    hU _ _ (hξ' y) (fun σ h => by simp [ξ', hs σ h]) j
  have hA0 : Nonneg A := Step.mat_nonneg G _ (tanh_nonneg ((hJ s(u, v)).1.trans (hJ s(u, v)).2)) hγ0
  have hent : ∀ j, ∑ y, siteEnt (pinWeight J' G S τ (obsField t u v g y)) (ξ' y) j ≤
      siteEnt w ξ j := fun j => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      (siteEnt_channel hw0 hξ hws (obs t u v) (obs_nonneg t0 t1 u v)
        (fun σ => (obs_sum t u v σ).le) (fun σ _ => obs_sum t u v σ) j)
    have e : (fun σ => obs t u v y σ * w σ) = fun σ =>
        Real.exp (-lam t) / 2 * pinWeight J' G S τ (obsField t u v g y) σ :=
      funext fun σ => pinWeight_obs t0 t1 huv h1 h2 y σ
    rw [e, siteEnt_smul_weight (by positivity)]
  have hmass : ∑ y, ∑ σ, ξ' y σ = n := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => by
      simp only [ξ', ← Finset.sum_mul, obs_sum, one_mul]
  have hs0 : ∀ y j, 0 ≤ siteEnt (pinWeight J' G S τ (obsField t u v g y)) (ξ' y) j := fun y j => by
    have hw1 : IsWeight (pinWeight J' G S τ (obsField t u v g y)) := pinWeight_isWeight
    have hws1 : ∀ σ, pinWeight J' G S τ (obsField t u v g y) σ = 0 → ξ' y σ = 0 := fun σ h => by
      simp [ξ', hs σ fun h' => (pinWeight_pos h').ne' h]
    exact siteEnt_nonneg' hw1 (hξ' y) hws1 j
  have hY : ∀ j, ∑ y, Y y j ≤ 2 * √(n * siteEnt w ξ j) := fun j => by
    simp only [Y, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_congr rfl fun y _ => Real.sqrt_mul (Finset.sum_nonneg fun σ _ => hξ' y σ)
      (siteEnt (pinWeight J' G S τ (obsField t u v g y)) (ξ' y) j)]
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun y => Finset.sum_nonneg fun σ _ => hξ' y σ)
      fun y => hs0 y j).trans ?_
    rw [hmass, ← Real.sqrt_mul (Finset.sum_nonneg fun σ _ => hξ σ)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hent j)
      (Finset.sum_nonneg fun σ _ => hξ σ))
  have step := dev_obs (S := S) (τ := τ) (g := g) t0 t1 huv h1 h2 (fun a b => (cov a b).1) ξ i
  rw [hγ] at step
  have bound : ∀ y, |dev (ξ' y) (π' y) i| + γ * (scov (pinLaw J G S τ g) i u +
      scov (pinLaw J G S τ g) i v) * (|dev (ξ' y) (π' y) u| + |dev (ξ' y) (π' y) v|) ≤
        ∑ k, (U + A * U) i k * Y y k := fun y => by
    have b1 : γ * (scov (pinLaw J G S τ g) i u + scov (pinLaw J G S τ g) i v) *
        (|dev (ξ' y) (π' y) u| + |dev (ξ' y) (π' y) v|) ≤ ∑ j, A i j * |dev (ξ' y) (π' y) j| := by
      rw [hA, mat_apply G Sᶜ _ _ huv.ne fun j => |dev (ξ' y) (π' y) j|]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (cov i u).2 (cov i v).2) hγ0) (by positivity)
    have b2 : ∑ j, A i j * |dev (ξ' y) (π' y) j| ≤ ∑ k, (A * U) i k * Y y k := by
      calc ∑ j, A i j * |dev (ξ' y) (π' y) j| ≤ ∑ j, A i j * ∑ k, U j k * Y y k :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdev y j) (hA0 i j)
        _ = ∑ k, (A * U) i k * Y y k := by
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_le_add (hdev y i) (b1.trans b2)
  refine step.trans ((Finset.sum_le_sum fun y _ => bound y).trans ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hY k) ((hU0.add (hA0.mul hU0)) i k)

end Controls

end CriticalMixing.IsingUpper.Cost
