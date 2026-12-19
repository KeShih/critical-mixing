import CriticalMixing.Core.Chain

/-!
# Changing spin coordinates

Flipping a fixed subset of the spins and multiplying all weights by a positive
constant conjugates the single-site heat-bath kernels at every time.
-/

noncomputable section

open Finset

namespace CriticalMixing.Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

def flipBit (a : Bool) : Equiv.Perm Bool where
  toFun b := if a then !b else b
  invFun b := if a then !b else b
  left_inv b := by cases a <;> simp
  right_inv b := by cases a <;> simp

def flip (c : V → Bool) : Equiv.Perm (V → Bool) where
  toFun x v := flipBit (c v) (x v)
  invFun x v := (flipBit (c v)).symm (x v)
  left_inv x := by funext v; simp
  right_inv x := by funext v; simp

omit [Fintype V] in
lemma flip_update (c x : V → Bool) (v : V) (b : Bool) :
    flip c (Function.update x v b) = Function.update (flip c x) v (flipBit (c v) b) := by
  funext u
  by_cases h : u = v
  · subst h; simp [flip]
  · simp [flip, h]

variable {c : V → Bool} {w w' : (V → Bool) → ℝ} {a : ℝ}
    (ha : 0 < a) (h : ∀ x, w' (flip c x) = a * w x)

include ha h

lemma gibbs_flip (x : V → Bool) : gibbs w' (flip c x) = gibbs w x := by
  have hZ : ∑ y, w' y = a * ∑ y, w y := by
    rw [← Equiv.sum_comp (flip c) w', mul_sum]
    exact sum_congr rfl fun y _ => h y
  rw [gibbs, gibbs, hZ, h, mul_div_mul_left _ _ ha.ne']

lemma glauber_flip (x y : V → Bool) : glauber w' (flip c x) (flip c y) = glauber w x y := by
  unfold glauber
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have he : (∀ u, u ≠ v → flip c y u = flip c x u) ↔ ∀ u, u ≠ v → y u = x u :=
    ⟨fun e u hu => (flipBit (c u)).injective (e u hu),
      fun e u hu => congrArg (flipBit (c u)) (e u hu)⟩
  have hD : ∑ b, w' (Function.update (flip c x) v b) = a * ∑ b, w (Function.update x v b) := by
    rw [← Equiv.sum_comp (flipBit (c v)) (fun b => w' (Function.update (flip c x) v b)), mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← flip_update, h]
  simp only [he, h, hD, mul_div_mul_left _ _ ha.ne']

lemma power_flip (k : ℕ) (x y : V → Bool) :
    (glauber w' ^ k) (flip c x) (flip c y) = (glauber w ^ k) x y := by
  induction k generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Equiv.sum_comp (flip c) _).symm.trans (sum_congr rfl fun z _ => ?_)
    rw [ih, glauber_flip ha h]

lemma distance_flip (k : ℕ) (x : V → Bool) :
    tv ((glauber w' ^ k) (flip c x)) (gibbs w') = tv ((glauber w ^ k) x) (gibbs w) := by
  unfold tv
  congr 1
  refine (Equiv.sum_comp (flip c) _).symm.trans (sum_congr rfl fun y _ => ?_)
  rw [power_flip ha h, gibbs_flip ha h]

theorem tmix_flip : tmix w' = tmix w := by
  have he (k : ℕ) :
      (∀ x, 0 < w' x → tv ((glauber w' ^ k) x) (gibbs w') ≤ 1 / 4) ↔
      (∀ x, 0 < w x → tv ((glauber w ^ k) x) (gibbs w) ≤ 1 / 4) := by
    rw [← (flip c).forall_congr_right]
    simp only [h, mul_pos_iff_of_pos_left ha, distance_flip ha h]
  unfold tmix
  simp_rw [he]

end CriticalMixing.Ising
