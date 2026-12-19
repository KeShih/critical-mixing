import CriticalMixing.HardCore.Lower.Basic

/-!
# Linear observables of the hard-core model

`lin ε σ = ∑ v, ε v 1[σ v]`. One heat-bath step changes it by at most `|ε v|`, and a vertex is occupied
with conditional probability at most `lam`, so `n * dirichlet ≤ lam * ∑ v, ε v ^ 2`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real Finset

open scoped Classical

namespace CriticalMixing.HCLower

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A linear function of the occupation indicators. -/
def lin (ε : V → ℝ) (σ : V → Bool) : ℝ := ∑ v, ε v * (if σ v then 1 else 0)

lemma weight_nonneg {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (σ : V → Bool) :
    0 ≤ hardCoreWeight a G σ := by
  unfold hardCoreWeight; split_ifs <;> positivity

lemma weight_empty (a : ℝ) (G : SimpleGraph V) : hardCoreWeight a G (fun _ => false) = 1 := by
  simp [hardCoreWeight]

lemma part_pos {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) : 0 < ∑ σ, hardCoreWeight a G σ := by
  refine Finset.sum_pos' (fun σ _ => weight_nonneg ha G σ) ⟨fun _ => false, mem_univ _, ?_⟩
  rw [weight_empty]; exact one_pos

lemma gibbs_nonneg {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (σ : V → Bool) :
    0 ≤ gibbs (hardCoreWeight a G) σ :=
  div_nonneg (weight_nonneg ha G σ) (part_pos ha G).le

lemma sum_gibbs {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) :
    ∑ σ, gibbs (hardCoreWeight a G) σ = 1 := by
  unfold gibbs; rw [← Finset.sum_div, div_self (part_pos ha G).ne']


lemma sum_update_bool (v : V) (F : (V → Bool) → ℝ) :
    ∑ σ, ∑ b, F (Function.update σ v b) = 2 * ∑ σ, F σ := by
  have hinv : Function.Involutive (fun σ : V → Bool => Function.update σ v (!σ v)) := by
    intro σ; simp
  have h1 : ∀ σ : V → Bool, ∑ b, F (Function.update σ v b)
      = F σ + F (Function.update σ v (!σ v)) := by
    intro σ
    have h := Function.update_eq_self v σ
    rw [Fintype.sum_bool]
    cases hb : σ v
    · rw [hb] at h; rw [h, add_comm]; rfl
    · rw [hb] at h; rw [h]; rfl
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib]
  have h2 : ∑ σ : V → Bool, F (Function.update σ v (!σ v)) = ∑ σ, F σ :=
    Equiv.sum_comp hinv.toPerm F
  rw [h2]; ring

/-- Adding a vertex multiplies the weight by at most the activity. -/
lemma weight_update_le {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (σ : V → Bool) (v : V) :
    hardCoreWeight a G (Function.update σ v true) ≤
      a * hardCoreWeight a G (Function.update σ v false) := by
  by_cases h : ∀ u w, G.Adj u w →
      ¬(Function.update σ v true u = true ∧ Function.update σ v true w = true)
  · have h' : ∀ u w, G.Adj u w →
        ¬(Function.update σ v false u = true ∧ Function.update σ v false w = true) := by
      intro u w huw ⟨hu, hw⟩
      refine h u w huw ⟨?_, ?_⟩
      · by_cases e : u = v
        · subst e; simp
        · rw [Function.update_of_ne e] at hu ⊢; exact hu
      · by_cases e : w = v
        · subst e; simp
        · rw [Function.update_of_ne e] at hw ⊢; exact hw
    unfold hardCoreWeight
    rw [ite_eq_left h, ite_eq_left h']
    have e : (univ.filter fun u => Function.update σ v true u = true)
        = insert v (univ.filter fun u => Function.update σ v false u = true) := by
      ext u; by_cases e : u = v
      · subst e; simp
      · simp [e]
    rw [e, Finset.card_insert_of_notMem (by simp), pow_succ, mul_comm]
  · unfold hardCoreWeight
    rw [ite_eq_right h]
    exact mul_nonneg ha.le (weight_nonneg ha G _)

lemma lin_update (ε : V → ℝ) (σ : V → Bool) (v : V) (b : Bool) :
    lin ε (Function.update σ v b) =
      lin ε (Function.update σ v false) + ε v * (if b then 1 else 0) := by
  unfold lin
  rw [← Finset.add_sum_erase _ _ (mem_univ v), ← Finset.add_sum_erase _ _ (mem_univ v)]
  have : ∀ c, ∑ x ∈ univ.erase v, ε x * (if Function.update σ v c x then (1 : ℝ) else 0)
      = ∑ x ∈ univ.erase v, ε x * (if σ x then 1 else 0) := by
    intro c
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, this]; simp; ring

lemma condExp_update (w : (V → Bool) → ℝ) (v : V) (f : (V → Bool) → ℝ) (σ : V → Bool) (b : Bool) :
    condExp w v f (Function.update σ v b) = condExp w v f σ := by
  unfold condExp; simp

lemma two_point {p q x y m c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : (p + q) * m = p * x + q * y) :
    p * (x - m) ^ 2 + q * (y - m) ^ 2 ≤ p * (x - c) ^ 2 + q * (y - c) ^ 2 := by
  have : p * (x - c) ^ 2 + q * (y - c) ^ 2 - (p * (x - m) ^ 2 + q * (y - m) ^ 2)
      = (p + q) * (m - c) ^ 2 := by linear_combination (2 * c - 2 * m) * hm
  nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg (m - c))]

lemma condExp_spec {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (v : V) (f : (V → Bool) → ℝ)
    (σ : V → Bool) :
    (w (Function.update σ v true) + w (Function.update σ v false)) * condExp w v f σ =
      w (Function.update σ v true) * f (Function.update σ v true) +
        w (Function.update σ v false) * f (Function.update σ v false) := by
  unfold condExp
  simp only [Fintype.sum_bool]
  rcases eq_or_ne (w (Function.update σ v true) + w (Function.update σ v false)) 0 with h | h
  · have h1 := hw (Function.update σ v true)
    have h2 := hw (Function.update σ v false)
    have h3 : w (Function.update σ v true) = 0 := by linarith
    have h4 : w (Function.update σ v false) = 0 := by linarith
    simp [h3, h4]
  · field_simp

/-- The conditional mean minimizes the conditional square error. -/
lemma local_var_le {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 ≤ w σ) (v : V) (f : (V → Bool) → ℝ)
    (g : (V → Bool) → ℝ) (hg : ∀ σ b, g (Function.update σ v b) = g σ) :
    ∑ σ, w σ * (f σ - condExp w v f σ) ^ 2 ≤ ∑ σ, w σ * (f σ - g σ) ^ 2 := by
  have h1 := sum_update_bool v fun σ => w σ * (f σ - condExp w v f σ) ^ 2
  have h2 := sum_update_bool v fun σ => w σ * (f σ - g σ) ^ 2
  have : ∑ σ, ∑ b, w (Function.update σ v b) *
        (f (Function.update σ v b) - condExp w v f (Function.update σ v b)) ^ 2
      ≤ ∑ σ, ∑ b, w (Function.update σ v b) *
        (f (Function.update σ v b) - g (Function.update σ v b)) ^ 2 := by
    refine Finset.sum_le_sum fun σ _ => ?_
    simp only [Fintype.sum_bool, condExp_update, hg]
    exact two_point (hw _) (hw _) (condExp_spec hw v f σ)
  linarith

/-- `n * dirichlet ≤ a * ∑ ε²` for linear observables. -/
lemma dirichlet_lin_le {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (ε : V → ℝ) :
    dirichlet (hardCoreWeight a G) (lin ε) ≤ a * (∑ v, ε v ^ 2) / Fintype.card V := by
  unfold dirichlet
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hZ := part_pos ha G
  set w := hardCoreWeight a G with hwdef
  have hw : ∀ σ, 0 ≤ w σ := weight_nonneg ha G
  have e : ∀ f : (V → Bool) → ℝ, ∑ σ, gibbs w σ * (f σ) ^ 2
      = (∑ σ, w σ * (f σ) ^ 2) / ∑ τ, w τ := by
    intro f; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => ?_
    unfold gibbs; ring
  rw [e fun σ => lin ε σ - condExp w v (lin ε) σ, div_le_iff₀ hZ]
  refine (local_var_le hw v (lin ε) (fun σ => lin ε (Function.update σ v false))
    (fun σ b => by simp)).trans ?_
  have h2 := sum_update_bool v fun σ => w σ * (lin ε σ - lin ε (Function.update σ v false)) ^ 2
  have h3 := sum_update_bool v w
  have : ∑ σ, ∑ b, w (Function.update σ v b) * (lin ε (Function.update σ v b) -
        lin ε (Function.update (Function.update σ v b) v false)) ^ 2
      ≤ ∑ σ, a * ε v ^ 2 * ∑ b, w (Function.update σ v b) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    simp only [Fintype.sum_bool, Function.update_idem, lin_update ε σ v true]
    have h := weight_update_le ha G σ v
    have h0 := hw (Function.update σ v true)
    have hε := sq_nonneg (ε v)
    rw [← hwdef] at h
    simp only [ite_true, mul_one, add_sub_cancel_left, sub_self]
    nlinarith [mul_le_mul_of_nonneg_right h hε, mul_nonneg (mul_nonneg ha.le hε) h0]
  rw [← Finset.mul_sum, h3] at this
  nlinarith

lemma dirichlet_lin_pos {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (ε : V → ℝ) {v : V}
    (hv : ε v ≠ 0) : 0 < dirichlet (hardCoreWeight a G) (lin ε) := by
  unfold dirichlet
  have : Nonempty V := ⟨v⟩
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine div_pos ?_ hc
  have hnn : ∀ u, ∀ σ, 0 ≤ gibbs (hardCoreWeight a G) σ *
      (lin ε σ - condExp (hardCoreWeight a G) u (lin ε) σ) ^ 2 :=
    fun u σ => mul_nonneg (gibbs_nonneg ha G σ) (sq_nonneg _)
  refine Finset.sum_pos' (fun u _ => Finset.sum_nonneg fun σ _ => hnn u σ) ⟨v, mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun σ _ => hnn v σ) ⟨fun _ => false, mem_univ _, ?_⟩
  have h0 : Function.update (fun _ : V => false) v false = fun _ => false := by
    simp
  have h1 : hardCoreWeight a G (Function.update (fun _ => false) v true) = a := by
    unfold hardCoreWeight
    rw [ite_eq_left]
    · have : (univ.filter fun u => Function.update (fun _ : V => false) v true u = true) = {v} := by
        ext u; by_cases e : u = v
        · subst e; simp
        · simp [e]
      rw [this]; simp
    · intro u x hux ⟨hu, hx⟩
      have hu' : u = v := by
        by_contra e; rw [Function.update_of_ne e] at hu; exact absurd hu (by simp)
      have hx' : x = v := by
        by_contra e; rw [Function.update_of_ne e] at hx; exact absurd hx (by simp)
      subst hu'; subst hx'; exact G.loopless.irrefl _ hux
  have hspec := condExp_spec (weight_nonneg ha G) v (lin ε) (fun _ => false)
  rw [lin_update ε _ v true, h0, h1, weight_empty] at hspec
  have hl0 : lin ε (fun _ : V => false) = 0 := by simp [lin]
  rw [hl0] at hspec ⊢
  have hg : 0 < gibbs (hardCoreWeight a G) (fun _ : V => false) := by
    unfold gibbs; rw [weight_empty]; exact div_pos one_pos (part_pos ha G)
  refine mul_pos hg ?_
  have : condExp (hardCoreWeight a G) v (lin ε) (fun _ => false) ≠ 0 := by
    intro h; rw [h] at hspec
    simp only [ite_true, mul_zero, mul_one, zero_add, add_zero] at hspec
    exact (mul_ne_zero ha.ne' hv) hspec.symm
  rw [zero_sub, neg_sq]; positivity

/-- The variance of an observable of mean zero which is at least `t` with probability at least `c`. -/
lemma variance_ge {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (f : (V → Bool) → ℝ) {c t : ℝ}
    (ht : 0 ≤ t) (h0 : ∑ σ, hardCoreWeight a G σ * f σ = 0)
    (h : c * ∑ σ, hardCoreWeight a G σ ≤ ∑ σ, if t ≤ f σ then hardCoreWeight a G σ else 0) :
    c * t ^ 2 ≤ variance (gibbs (hardCoreWeight a G)) f := by
  have hZ := part_pos ha G
  have hm : mean (gibbs (hardCoreWeight a G)) f = 0 := by
    unfold mean gibbs
    have : ∀ σ, hardCoreWeight a G σ / (∑ τ, hardCoreWeight a G τ) * f σ
        = (hardCoreWeight a G σ * f σ) / ∑ τ, hardCoreWeight a G τ := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => this σ, ← Finset.sum_div, h0, zero_div]
  unfold variance
  rw [hm]
  have h1 : ∀ σ, (if t ≤ f σ then hardCoreWeight a G σ else 0) * t ^ 2 / (∑ τ, hardCoreWeight a G τ)
      ≤ gibbs (hardCoreWeight a G) σ * (f σ - 0) ^ 2 := by
    intro σ
    unfold gibbs
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have hw := weight_nonneg ha G σ
    split_ifs with hs
    · rw [sub_zero]; gcongr
    · rw [zero_mul]; positivity
  refine le_trans ?_ (Finset.sum_le_sum fun σ _ => h1 σ)
  rw [← Finset.sum_div, ← Finset.sum_mul, le_div_iff₀ hZ]
  nlinarith [sq_nonneg t]

/-- The indicator of one vertex already has relaxation time at least `n`. -/
lemma single_vertex {a : ℝ} (ha : 0 < a) (G : SimpleGraph V) (v : V) :
    Fintype.card V * dirichlet (hardCoreWeight a G) (lin (Pi.single v 1)) ≤
      variance (gibbs (hardCoreWeight a G)) (lin (Pi.single v 1)) := by
  have : Nonempty V := ⟨v⟩
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold dirichlet
  rw [mul_div_cancel₀ _ hc.ne']
  have hZ := part_pos ha G
  set w := hardCoreWeight a G with hwdef
  have hw : ∀ σ, 0 ≤ w σ := weight_nonneg ha G
  set f := lin (Pi.single v (1 : ℝ)) with hf
  have e : ∀ f : (V → Bool) → ℝ, ∑ σ, gibbs w σ * (f σ) ^ 2
      = (∑ σ, w σ * (f σ) ^ 2) / ∑ τ, w τ := by
    intro f; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => ?_
    unfold gibbs; ring
  have hother : ∀ u, u ≠ v → ∑ σ, gibbs w σ * (f σ - condExp w u f σ) ^ 2 = 0 := by
    intro u hu
    rw [e fun σ => f σ - condExp w u f σ]
    have h1 := local_var_le hw u f f (fun σ b => by
      have h2 := lin_update (Pi.single v (1 : ℝ)) σ u b
      have h3 := lin_update (Pi.single v (1 : ℝ)) σ u (σ u)
      rw [Pi.single_eq_of_ne hu, zero_mul, add_zero] at h2 h3
      rw [Function.update_eq_self] at h3
      rw [hf, h2, h3])
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at h1
    have h2 : 0 ≤ ∑ σ, w σ * (f σ - condExp w u f σ) ^ 2 :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (hw σ) (sq_nonneg _)
    rw [le_antisymm h1 h2, zero_div]
  rw [Finset.sum_eq_single v (fun u _ hu => hother u hu) (by simp)]
  unfold variance
  rw [e fun σ => f σ - condExp w v f σ, e fun σ => f σ - mean (gibbs w) f]
  exact div_le_div_of_nonneg_right
    (local_var_le hw v f (fun _ => mean (gibbs w) f) (fun _ _ => rfl)) hZ.le

end CriticalMixing.HCLower
