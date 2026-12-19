import CriticalMixing.Core.Defs
import CriticalMixing.Ising.Lower.Worm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-!
# The partial magnetization as an observable

`obs ι` is the sum of the spins on the range of `ι : W ↪ V`. For every positive weight its Dirichlet form is positive
and at most `4 |W| / |V|`. For the Ising model on the image of a graph on `W`, the variance of `obs ι` is the quotient of
the two edge-set sums of the high-temperature expansion.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CriticalMixing.IsingLower

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The sum of the spins on the range of `ι`. -/
def obs (ι : W ↪ V) (σ : V → Bool) : ℝ := ∑ z, spin (σ (ι z))

/-- The indicator of the range of `ι`. -/
def ind (ι : W ↪ V) (v : V) : ℝ := if v ∈ univ.map ι then 1 else 0

lemma ind_nonneg (ι : W ↪ V) (v : V) : 0 ≤ ind ι v := by unfold ind; split_ifs <;> norm_num

lemma ind_sq (ι : W ↪ V) (v : V) : ind ι v ^ 2 = ind ι v := by unfold ind; split_ifs <;> norm_num

lemma sum_ind (ι : W ↪ V) : ∑ v, ind ι v = Fintype.card W := by
  unfold ind
  rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, card_map, card_univ]
  simp

lemma obs_update (ι : W ↪ V) (σ : V → Bool) (v : V) (b : Bool) :
    obs ι (Function.update σ v b) = obs ι σ + ind ι v * (spin b - spin (σ v)) := by
  have h : ∀ τ : V → Bool, obs ι τ = ∑ x ∈ univ.map ι, spin (τ x) := fun τ => by rw [sum_map]; rfl
  rw [h, h]
  by_cases hv : v ∈ univ.map ι
  · rw [← add_sum_erase _ _ hv, ← add_sum_erase _ (fun x => spin (σ x)) hv]
    have : ∑ x ∈ (univ.map ι).erase v, spin (Function.update σ v b x) = ∑ x ∈ (univ.map ι).erase v, spin (σ x) :=
      sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
    rw [this, Function.update_self, ind, ite_eq_left hv]
    ring
  · rw [ind, ite_eq_right hv, zero_mul, add_zero]
    refine sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne fun h => hv (by rw [← h]; exact hx)]

section Dirichlet

variable {w : (V → Bool) → ℝ}

lemma sub_condExp (hw : ∀ σ, 0 < w σ) (ι : W ↪ V) (v : V) (σ : V → Bool) :
    obs ι σ - condExp w v (obs ι) σ = ind ι v * ((∑ b, w (Function.update σ v b) * (spin (σ v) - spin b)) /
      ∑ b, w (Function.update σ v b)) := by
  have h : ∑ b, w (Function.update σ v b) ≠ 0 := (sum_pos (fun b _ => hw _) univ_nonempty).ne'
  unfold condExp
  rw [sub_eq_iff_eq_add, ← mul_div_assoc, ← add_div, eq_div_iff h, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [obs_update]
  ring

lemma sq_sub_condExp_le (hw : ∀ σ, 0 < w σ) (ι : W ↪ V) (v : V) (σ : V → Bool) :
    (obs ι σ - condExp w v (obs ι) σ) ^ 2 ≤ 4 * ind ι v := by
  have h : 0 < ∑ b, w (Function.update σ v b) := sum_pos (fun b _ => hw _) univ_nonempty
  have h1 : |(∑ b, w (Function.update σ v b) * (spin (σ v) - spin b)) / ∑ b, w (Function.update σ v b)| ≤ 2 := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_pos (hw _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw _).le
    refine (abs_sub _ _).trans ?_
    rw [abs_spin, abs_spin]; norm_num
  rw [sub_condExp hw, mul_pow, ind_sq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg ι v)
  rw [← sq_abs]
  nlinarith [abs_nonneg ((∑ b, w (Function.update σ v b) * (spin (σ v) - spin b)) /
    ∑ b, w (Function.update σ v b))]

lemma gibbs_pos (hw : ∀ σ, 0 < w σ) (σ : V → Bool) : 0 < gibbs w σ :=
  div_pos (hw σ) (sum_pos (fun τ _ => hw τ) univ_nonempty)

lemma sum_gibbs (hw : ∀ σ, 0 < w σ) : ∑ σ, gibbs w σ = 1 := by
  unfold gibbs
  rw [← sum_div, div_self (sum_pos (fun τ _ => hw τ) univ_nonempty).ne']

theorem dirichlet_obs_le (hw : ∀ σ, 0 < w σ) (ι : W ↪ V) :
    dirichlet w (obs ι) ≤ 4 * Fintype.card W / Fintype.card V := by
  unfold dirichlet
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_ind ι, mul_sum]
  refine sum_le_sum fun v _ => ?_
  calc ∑ σ, gibbs w σ * (obs ι σ - condExp w v (obs ι) σ) ^ 2
      ≤ ∑ σ, gibbs w σ * (4 * ind ι v) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (sq_sub_condExp_le hw ι v σ) (gibbs_pos hw σ).le
    _ = 4 * ind ι v := by rw [← sum_mul, sum_gibbs hw, one_mul]

theorem dirichlet_obs_pos (hw : ∀ σ, 0 < w σ) (ι : W ↪ V) (z : W) : 0 < dirichlet w (obs ι) := by
  have : Nonempty V := ⟨ι z⟩
  unfold dirichlet
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos)
  have hnn : ∀ v σ, 0 ≤ gibbs w σ * (obs ι σ - condExp w v (obs ι) σ) ^ 2 := fun v σ =>
    mul_nonneg (gibbs_pos hw σ).le (sq_nonneg _)
  refine sum_pos' (fun v _ => sum_nonneg fun σ _ => hnn v σ) ⟨ι z, mem_univ _, ?_⟩
  refine sum_pos' (fun σ _ => hnn _ σ) ⟨fun _ => true, mem_univ _, ?_⟩
  refine mul_pos (gibbs_pos hw _) (pow_pos ?_ 2)
  have h : 0 < ∑ b, w (Function.update (fun _ => true) (ι z) b) := sum_pos (fun b _ => hw _) univ_nonempty
  rw [sub_condExp hw, ind, ite_eq_left (mem_map_of_mem _ (mem_univ _)), one_mul]
  refine div_pos ?_ h
  rw [Fintype.sum_bool]
  have := hw (Function.update (fun _ => true) (ι z) false)
  simp only [spin]
  norm_num
  linarith

/-- For a weight invariant under the global flip, the observable is centred. -/
theorem variance_obs (hflip : ∀ σ, w (fun x => !σ x) = w σ) (ι : W ↪ V) :
    variance (gibbs w) (obs ι) = (∑ σ, w σ * obs ι σ ^ 2) / ∑ σ, w σ := by
  have h1 : ∑ σ, w σ * obs ι σ = 0 := by
    have h2 : ∑ σ, w σ * obs ι σ = -∑ σ, w σ * obs ι σ := by
      have hinv : Function.Involutive fun σ : V → Bool => fun x => !σ x := fun σ => by simp
      refine (Equiv.sum_comp hinv.toPerm fun σ => w σ * obs ι σ).symm.trans ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun σ _ => ?_
      have : obs ι (fun x => !σ x) = -obs ι σ := by
        unfold obs; simp only [spin_not, sum_neg_distrib]
      change w (fun x => !σ x) * obs ι (fun x => !σ x) = _
      rw [this, hflip]
      ring
    linarith
  have h3 : mean (gibbs w) (obs ι) = 0 := by
    unfold mean gibbs
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div, h1, zero_div]
  unfold variance
  rw [h3, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold gibbs
  rw [sub_zero]
  ring

end Dirichlet

section Ising

lemma exp_mul_eq (β : ℝ) (x : W → Bool) (e : Sym2 W) :
    Real.exp (β * es x e) = Real.cosh β * (1 + Real.tanh β * es x e) := by
  have hc := (Real.cosh_pos β).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases es_eq_or x e with h | h <;> rw [h]
  · rw [mul_one, mul_one, mul_add, mul_one, mul_div_cancel₀ _ hc, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hc, ← sub_eq_add_neg,
      Real.cosh_sub_sinh]

variable (G : SimpleGraph W) [DecidableRel G.Adj]

lemma sum_edges_map (ι : W ↪ V) (inst : Fintype (G.map ι).edgeSet) (g : Sym2 V → ℝ) :
    ∑ e ∈ @SimpleGraph.edgeFinset _ (G.map ι) inst, g e = ∑ e ∈ G.edgeFinset, g (ι.sym2Map e) := by
  rw [← sum_map]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  rw [@SimpleGraph.mem_edgeFinset _ _ _ inst, SimpleGraph.edgeSet_map, mem_map]
  simp only [SimpleGraph.mem_edgeFinset]
  rfl

lemma isingWeight_map (β : ℝ) (ι : W ↪ V) (σ : V → Bool) :
    isingWeight β (G.map ι) σ
      = Real.cosh β ^ #G.edgeFinset * ∏ e ∈ G.edgeFinset, (1 + Real.tanh β * es (σ ∘ ι) e) := by
  unfold isingWeight
  rw [← prod_const, ← prod_mul_distrib, sum_edges_map, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [← exp_mul_eq]
  induction e with
  | _ a b => rfl

lemma isingWeight_pos (β : ℝ) (H : SimpleGraph V) (σ : V → Bool) : 0 < isingWeight β H σ := Real.exp_pos _

lemma isingWeight_flip (β : ℝ) (H : SimpleGraph V) (σ : V → Bool) :
    isingWeight β H (fun x => !σ x) = isingWeight β H σ := by
  unfold isingWeight
  congr 2
  refine sum_congr rfl fun e _ => ?_
  induction e with
  | _ a b => simp [spin_not]

/-- **The variance of the observable** in terms of edge sets. -/
theorem variance_ising [Nonempty W] (β : ℝ) (ι : W ↪ V) :
    variance (gibbs (isingWeight β (G.map ι))) (obs ι)
      = (∑ u, ∑ v, ∑ F ∈ G.edgeFinset.powerset, if Par F u v then Real.tanh β ^ #F else 0) /
        ∑ F ∈ G.edgeFinset.powerset, if (∀ z, Even (deg F z)) then Real.tanh β ^ #F else 0 := by
  have hE := not_isDiag_of_subset G (Subset.refl G.edgeFinset)
  have hexp : ∀ u v, ∑ σ : V → Bool, isingWeight β (G.map ι) σ * (spin (σ (ι u)) * spin (σ (ι v)))
      = Real.cosh β ^ #G.edgeFinset * 2 ^ Fintype.card V *
        ∑ F ∈ G.edgeFinset.powerset, if Par F u v then Real.tanh β ^ #F else 0 := by
    intro u v
    have h := expansion ι G.edgeFinset hE (fun _ => Real.tanh β) u v
    simp only [prod_const] at h
    rw [mul_assoc, ← h, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [isingWeight_map]
    ring
  have h1 : ∑ σ, isingWeight β (G.map ι) σ * obs ι σ ^ 2
      = Real.cosh β ^ #G.edgeFinset * 2 ^ Fintype.card V *
        ∑ u, ∑ v, ∑ F ∈ G.edgeFinset.powerset, if Par F u v then Real.tanh β ^ #F else 0 := by
    rw [mul_sum]
    simp_rw [mul_sum univ, ← hexp]
    have : ∀ σ : V → Bool, isingWeight β (G.map ι) σ * obs ι σ ^ 2
        = ∑ u, ∑ v, isingWeight β (G.map ι) σ * (spin (σ (ι u)) * spin (σ (ι v))) := by
      intro σ
      rw [obs, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun u _ => mul_sum _ _ _
    simp_rw [this]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  have h2 : ∑ σ, isingWeight β (G.map ι) σ
      = Real.cosh β ^ #G.edgeFinset * 2 ^ Fintype.card V *
        ∑ F ∈ G.edgeFinset.powerset, if (∀ z, Even (deg F z)) then Real.tanh β ^ #F else 0 := by
    obtain ⟨u⟩ := ‹Nonempty W›
    have h3 := hexp u u
    simp only [spin_mul_self, mul_one] at h3
    rw [h3]
    congr 1
    refine sum_congr rfl fun F _ => if_congr ?_ rfl rfl
    refine forall_congr' fun z => ?_
    by_cases h : z = u <;> simp [h, Nat.even_add_one]
  rw [variance_obs (isingWeight_flip β _), h1, h2, mul_div_mul_left]
  have := Real.cosh_pos β
  positivity

/-- A regular graph together with isolated vertices. -/
theorem maxDegree_map [Nonempty W] {Δ : ℕ} (hG : ∀ v, G.degree v = Δ) (ι : W ↪ V) [DecidableRel (G.map ι).Adj] :
    (G.map ι).maxDegree = Δ := by
  have h1 : ∀ z, (G.map ι).degree (ι z) = Δ := by
    intro z
    rw [← hG z, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map ι]
    congr 1
    ext x
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj, mem_map]
    constructor
    · rintro ⟨a, b, hab, ha, rfl⟩
      exact ⟨b, ι.injective ha ▸ hab, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨z, b, hb, rfl, rfl⟩
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x => ?_) ?_
  · by_cases hx : ∃ z, ι z = x
    · obtain ⟨z, rfl⟩ := hx
      exact (h1 z).le
    · have : (G.map ι).degree x = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj] at hy
        obtain ⟨a, b, _, ha, _⟩ := hy
        exact hx ⟨a, ha⟩
      omega
  · obtain ⟨z⟩ := ‹Nonempty W›
    rw [← h1 z]
    exact SimpleGraph.degree_le_maxDegree _ _

end Ising

end CriticalMixing.IsingLower
