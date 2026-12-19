import CriticalMixing.Ising.Upper.Influence.Branch
import CriticalMixing.Ising.Upper.Influence.Message

/-!
# Cancellation from different copies of a pin

Follow the recursion until a subtree fails to be clean to depth `L`.
There the discounted number of missing children is at least `d⁻ᴸ`.
This pays for the full range of the message, regardless of its sign.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d L : ℕ} {z : V} {sg : List V → Bool}

def zeroChoice (sg : List V → Bool) : Choice V := ⟨fun _ => 0, sg, fun _ => 0⟩

theorem sum_msg_error (hG : ∀ v, G.degree v ≤ d + 1) {x : List V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) (n : ℕ) (f g : List V → ℝ)
    (h : ∀ y ∈ ch G x, |f (y :: x) - g (y :: x)| ≤
      (d : ℝ)⁻¹ * (4 * d ^ L * acc G (d : ℝ)⁻¹ n (defi d G) (y :: x))) :
    |(∑ y ∈ ch G x, f (y :: x)) - ∑ y ∈ ch G x, g (y :: x)| ≤
      4 * d ^ L * acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, acc_succ]
  have h0 := mul_nonneg (by positivity : 0 ≤ 4 * (d : ℝ) ^ L) (defi_nonneg hG hx h2)
  linarith

theorem msg_zero_bound (hd : 2 ≤ d) (z : V) (sg : List V → Bool) (n : ℕ) {a : V} {t : List V} :
    |msg G (d : ℝ)⁻¹ {z} (zeroChoice sg) (n + 1) (a :: t)| ≤ 2 * (d : ℝ)⁻¹ := by
  obtain ⟨-, hb0, hb⟩ := inv_bounds hd
  refine le_trans ?_ (artanh_le_two_mul hb0.le hb)
  by_cases h : a ∈ ({z} : Finset V)
  · rw [msg_of_mem _ n h, abs_mul, spin_abs, one_mul, abs_of_nonneg (artanh_inv_nonneg hd)]
  · rw [msg_of_notMem _ n h]; exact abs_msgf_le hb0.le hb _

theorem msg_sign_error (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) {x : List V}
    (hx : IsNode G x) (h2 : 2 ≤ x.length) (hp : PositiveOnClean G d L z sg x) :
    |msg G (d : ℝ)⁻¹ {z} (zeroChoice sg) n x -
      msg G (d : ℝ)⁻¹ {z} (zeroChoice (fun _ => true)) n x| ≤
        (d : ℝ)⁻¹ * (4 * d ^ L * acc G (d : ℝ)⁻¹ (L + n) (defi d G) x) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hd0 : (0 : ℝ) < d := by linarith
  induction n generalizing x with
  | zero =>
    have h0 := acc_defi_nonneg hG (L + 0) hx h2
    rw [msg, msg, show (zeroChoice sg).bd x = 0 by rfl,
      show (zeroChoice (fun _ : List V => true)).bd x = 0 by rfl, sub_zero, abs_zero]
    positivity
  | succ n ih =>
    cases x with
    | nil => exact absurd rfl hx.2.2
    | cons a t =>
      by_cases hc : Clean d G L (a :: t)
      · by_cases ha : a ∈ ({z} : Finset V)
        · have haz := Finset.mem_singleton.mp ha
          subst a
          have hs := hp t (List.suffix_refl _) hx fun v hv hv' => by
            rwa [← hv.eq_of_length_le hv'.length_le]
          rw [msg_of_mem _ n ha, msg_of_mem _ n ha]
          have h0 := acc_defi_nonneg hG (L + (n + 1)) hx h2
          simp only [zeroChoice, hs, sub_self, abs_zero]
          positivity
        · rw [msg_of_notMem _ n ha, msg_of_notMem _ n ha]
          refine (msgf_lip hd' _ _).trans (mul_le_mul_of_nonneg_left ?_ hb0.le)
          simp only [top, zeroChoice, zero_add, ← Nat.add_assoc]
          exact sum_msg_error hG hx h2 (L + n)
            (msg G (d : ℝ)⁻¹ {z} (zeroChoice sg) n)
            (msg G (d : ℝ)⁻¹ {z} (zeroChoice (fun _ => true)) n) fun y hy =>
            ih (hx.cons hy) (by simp) (hp.cons hc)
      · have hb' : ((d : ℝ)⁻¹) ^ L ≤ acc G (d : ℝ)⁻¹ (L + (n + 1)) (defi d G) (a :: t) :=
          le_of_not_gt fun h => hc (clean_of_acc hd hG L _ _ hx h2 (by omega) h)
        refine (abs_sub _ _).trans ((add_le_add (msg_zero_bound hd z sg n)
          (msg_zero_bound hd z (fun _ => true) n)).trans ?_)
        calc 2 * (d : ℝ)⁻¹ + 2 * (d : ℝ)⁻¹ =
            (d : ℝ)⁻¹ * (4 * d ^ L * ((d : ℝ)⁻¹) ^ L) := by rw [inv_pow]; field_simp; ring
          _ ≤ _ := by gcongr

/-- Compare with a single positive pin on every copy, keeping zero boundary and field. -/
theorem top_sign_error (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (n : ℕ) {x t : List V}
    (hx : IsNode G x) (h2 : 2 ≤ x.length) (hc : Clean d G L x)
    (hy : z :: t ∈ desc G L x) (hs : sg (z :: t) = true) :
    |top G (d : ℝ)⁻¹ {z} (zeroChoice sg) n x -
      top G (d : ℝ)⁻¹ {z} (zeroChoice (fun _ => true)) n x| ≤
        4 * d ^ L * acc G (d : ℝ)⁻¹ (L + n + 1) (defi d G) x := by
  have hp := positiveOnClean_of_desc hG hx hy hs
  simp only [top, zeroChoice, zero_add]
  exact sum_msg_error hG hx h2 (L + n)
    (msg G (d : ℝ)⁻¹ {z} (zeroChoice sg) n)
    (msg G (d : ℝ)⁻¹ {z} (zeroChoice (fun _ => true)) n) fun y hy' =>
    msg_sign_error hd hG n (hx.cons hy') (by simp; omega) (hp.cons hc)

end CriticalMixing.IsingUpper.Influence
