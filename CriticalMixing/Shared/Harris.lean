import CriticalMixing.Shared.Average
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.FieldSimp

/-!
# A random set of vertices

A random set is a function `h : V → Bool` with independent values, where `h v` has law `κ v`.
`harris` is Harris' inequality for nonnegative functions that are all monotone in the same twisted
order: increasing in `h v` if `s v = true`, and decreasing otherwise. It comes from `fkg` in Mathlib.
`sum_hotShare` computes the mean share of a fixed vertex of `A` in the random set restricted to `A`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V]

/-- The weight of a random set with independent values. -/
def setLaw (κ : V → Bool → ℝ) (h : V → Bool) : ℝ := ∏ v, κ v (h v)

lemma setLaw_nonneg {κ : V → Bool → ℝ} (h0 : ∀ v b, 0 ≤ κ v b) (h : V → Bool) :
    0 ≤ setLaw κ h := Finset.prod_nonneg fun _ _ => h0 _ _

lemma sum_setLaw {κ : V → Bool → ℝ} (h1 : ∀ v, ∑ b, κ v b = 1) : ∑ h, setLaw κ h = 1 :=
  sum_prod_eq_one κ h1

lemma setLaw_lattice {κ : V → Bool → ℝ} (a b : V → Bool) :
    setLaw κ a * setLaw κ b ≤ setLaw κ (a ⊓ b) * setLaw κ (a ⊔ b) := by
  refine le_of_eq ?_
  unfold setLaw
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  cases a v <;> cases b v <;> simp [mul_comm]

/-- Harris' inequality for finitely many increasing functions. -/
lemma harris_mono {ι : Type} {κ : V → Bool → ℝ} (h0 : ∀ v b, 0 ≤ κ v b)
    (h1 : ∀ v, ∑ b, κ v b = 1) (I : Finset ι) (f : ι → (V → Bool) → ℝ)
    (hf0 : ∀ i ∈ I, ∀ h, 0 ≤ f i h) (hf : ∀ i ∈ I, Monotone (f i)) :
    ∏ i ∈ I, ∑ h, setLaw κ h * f i h ≤ ∑ h, setLaw κ h * ∏ i ∈ I, f i h := by
  induction I using Finset.induction_on with
  | empty => simp [sum_setLaw h1]
  | insert i I hi ih =>
    have hI0 : ∀ k ∈ I, ∀ h, 0 ≤ f k h := fun k hk => hf0 k (Finset.mem_insert_of_mem hk)
    have hI : ∀ k ∈ I, Monotone (f k) := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hi0 := hf0 i (Finset.mem_insert_self i I)
    rw [Finset.prod_insert hi]
    have hprod : Monotone fun h => ∏ k ∈ I, f k h := fun a b hab =>
      Finset.prod_le_prod₀ (fun k hk => hI0 k hk a) fun k hk => hI k hk hab
    have key := fkg (μ := setLaw κ) (f := f i) (g := fun h => ∏ k ∈ I, f k h)
      (fun h => setLaw_nonneg h0 h) (fun h => hi0 h)
      (fun h => Finset.prod_nonneg fun k hk => hI0 k hk h)
      (hf i (Finset.mem_insert_self i I)) hprod setLaw_lattice
    rw [sum_setLaw h1, one_mul] at key
    refine le_trans (mul_le_mul_of_nonneg_left (ih hI0 hI) ?_) (key.trans (le_of_eq ?_))
    · exact Finset.sum_nonneg fun h _ => mul_nonneg (setLaw_nonneg h0 h) (hi0 h)
    · exact Finset.sum_congr rfl fun h _ => by rw [Finset.prod_insert hi]

/-- Reverse the order at the vertices with `s v = false`. -/
def twist (s : V → Bool) (h : V → Bool) : V → Bool := fun v => if s v then h v else !h v

omit [Fintype V] in
lemma twist_twist (s h : V → Bool) : twist s (twist s h) = h := by
  funext v
  unfold twist
  split_ifs <;> simp

def twistEquiv (s : V → Bool) : (V → Bool) ≃ (V → Bool) :=
  ⟨twist s, twist s, twist_twist s, twist_twist s⟩

/-- **Harris' inequality in a twisted order.** -/
theorem harris {ι : Type} {κ : V → Bool → ℝ} (h0 : ∀ v b, 0 ≤ κ v b)
    (h1 : ∀ v, ∑ b, κ v b = 1) (s : V → Bool) (I : Finset ι) (f : ι → (V → Bool) → ℝ)
    (hf0 : ∀ i ∈ I, ∀ h, 0 ≤ f i h)
    (hf : ∀ i ∈ I, ∀ h h' : V → Bool, (∀ v, s v = true → h v = true → h' v = true) →
      (∀ v, s v = false → h' v = true → h v = true) → f i h ≤ f i h') :
    ∏ i ∈ I, ∑ h, setLaw κ h * f i h ≤ ∑ h, setLaw κ h * ∏ i ∈ I, f i h := by
  let κ' : V → Bool → ℝ := fun v b => κ v (if s v then b else !b)
  have hκ : ∀ h, setLaw κ (twist s h) = setLaw κ' h := fun h => rfl
  have e : ∀ g : (V → Bool) → ℝ, ∑ h, setLaw κ h * g h = ∑ h, setLaw κ' h * g (twist s h) := by
    intro g
    rw [← Equiv.sum_comp (twistEquiv s)]
    rfl
  simp only [e]
  refine harris_mono (κ := κ') (fun v b => h0 _ _) (fun v => ?_) I (fun i h => f i (twist s h))
    (fun i hi h => hf0 i hi _) fun i hi a b hab => hf i hi _ _ ?_ ?_
  · have := h1 v
    simp only [κ', Fintype.sum_bool] at this ⊢
    cases s v <;> simp <;> linarith
  · intro v hs hv
    simp only [twist, hs, ite_true] at hv ⊢
    exact hab v hv
  · intro v hs hv
    simp only [twist, hs, Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hv ⊢
    by_contra hc
    have := hab v (by simpa using hc)
    rw [hv] at this
    exact Bool.false_ne_true this

/-! ### The share of a vertex -/

/-- The law of a vertex status: `true` with probability `1 / (d + 1)`. -/
def hotLaw (d : ℕ) (_ : V) (b : Bool) : ℝ := if b then 1 / ((d : ℝ) + 1) else d / ((d : ℝ) + 1)

omit [Fintype V] in
lemma hotLaw_nonneg (d : ℕ) (v : V) (b : Bool) : 0 ≤ hotLaw d v b := by
  unfold hotLaw; split_ifs <;> positivity

omit [Fintype V] in
lemma sum_hotLaw (d : ℕ) (v : V) : ∑ b, hotLaw d v b = 1 := by
  have : ((d : ℝ) + 1) ≠ 0 := by positivity
  simp only [hotLaw, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- The hot vertices of `A`. -/
def hot (A : Finset V) (h : V → Bool) : Finset V := A.filter fun a => h a = true

/-- The share of `t` among the hot vertices of `A`. -/
def hotShare (A : Finset V) (h : V → Bool) (t : V) : ℝ :=
  if h t = true then 1 / ((hot A h).card : ℝ) else 0

omit [Fintype V] in
lemma sum_hotShare_add (A : Finset V) (h : V → Bool) :
    ∑ a ∈ A, hotShare A h a + (if hot A h = ∅ then 1 else 0) = 1 := by
  have e : ∑ a ∈ A, hotShare A h a = (hot A h).card * (1 / ((hot A h).card : ℝ)) := by
    unfold hotShare
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [e]
  split_ifs with h0
  · simp [h0]
  · have : ((hot A h).card : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Finset.card_ne_zero]
      exact Finset.ne_empty_iff_nonempty.1 h0
    field_simp
    simp

/-- All vertices of `A` have the same mean share. -/
lemma mean_hotShare_eq (d : ℕ) {A : Finset V} {a t : V} (ha : a ∈ A) (ht : t ∈ A) :
    ∑ h, setLaw (hotLaw d) h * hotShare A h a = ∑ h, setLaw (hotLaw d) h * hotShare A h t := by
  let σ : Equiv.Perm V := Equiv.swap a t
  have hσ : ∀ v, σ v ∈ A ↔ v ∈ A := by
    intro v
    simp only [σ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; simp [ha, ht]
    · subst h2; simp [ha, ht]
    · rfl
  let e : (V → Bool) ≃ (V → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  have he : ∀ h v, e h v = h (σ v) := by
    intro h v
    simp [e, σ, Equiv.arrowCongr]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e1 : setLaw (hotLaw d) (e h) = setLaw (hotLaw d) h := by
    unfold setLaw
    rw [← Equiv.prod_comp σ (fun v => hotLaw d v (h v))]
    exact Finset.prod_congr rfl fun v _ => by rw [he]; rfl
  have e2 : (hot A (e h)).card = (hot A h).card := by
    refine Finset.card_equiv σ fun v => ?_
    simp only [hot, Finset.mem_filter, he, hσ]
  have e3 : e h a = h t := by rw [he]; simp [σ]
  rw [e1]
  unfold hotShare
  rw [e2, e3]

/-- The mean share of a fixed vertex of `A`, together with the event that no vertex is hot. -/
lemma card_mul_mean_hotShare (d : ℕ) {A : Finset V} {t : V} (ht : t ∈ A) :
    (A.card : ℝ) * ∑ h, setLaw (hotLaw d) h * hotShare A h t +
      ∑ h, setLaw (hotLaw d) h * (if hot A h = ∅ then 1 else 0) = 1 := by
  have e1 : (A.card : ℝ) * ∑ h, setLaw (hotLaw d) h * hotShare A h t =
      ∑ h, setLaw (hotLaw d) h * ∑ a ∈ A, hotShare A h a := by
    simp only [Finset.mul_sum (s := A)]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a ha => mean_hotShare_eq d ha ht,
      Finset.sum_const, nsmul_eq_mul]
  rw [e1, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (sum_setLaw (sum_hotLaw (V := V) d))
  rw [← mul_add, sum_hotShare_add, mul_one]

/-- The probability that `w` is hot and the vertices of `D` are not. -/
lemma mean_only_hot (d : ℕ) {D : Finset V} {w : V} (hw : w ∉ D) :
    ∑ h, setLaw (hotLaw d) h * (if h w = true ∧ ∀ v ∈ D, h v = false then 1 else 0) =
      1 / ((d : ℝ) + 1) * (d / ((d : ℝ) + 1)) ^ D.card := by
  have h := sum_prod_indep (hotLaw (V := V) d) (sum_hotLaw d) id (insert w D)
    Function.injective_id.injOn (fun v b => if b = decide (v = w) then (1 : ℝ) else 0)
  have e : ∀ h : V → Bool, (if h w = true ∧ ∀ v ∈ D, h v = false then (1 : ℝ) else 0) =
      ∏ v ∈ insert w D, if h (id v) = decide (v = w) then (1 : ℝ) else 0 := by
    intro h
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one]
    congr 1
    simp only [Finset.mem_insert, forall_eq_or_imp, id, decide_true, eq_iff_iff]
    refine and_congr_right fun _ => forall₂_congr fun v hv => ?_
    have : v ≠ w := fun e => hw (e ▸ hv)
    simp [this]
  simp only [e]
  unfold setLaw
  rw [h, Finset.prod_insert hw]
  congr 1
  · simp [hotLaw]
  · rw [Finset.prod_congr rfl (g := fun _ => (d : ℝ) / ((d : ℝ) + 1)), Finset.prod_const]
    intro v hv
    have : v ≠ w := fun e => hw (e ▸ hv)
    simp [hotLaw, this]

end CriticalMixing.Shared
