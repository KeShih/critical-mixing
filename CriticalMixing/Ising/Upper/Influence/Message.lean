import CriticalMixing.Ising.Upper.Influence.Deficit
import CriticalMixing.Ising.Upper.Influence.Scalar
import Mathlib.Algebra.Order.Chebyshev

/-!
# Truncated messages (Step 1)

A `Choice` fixes boundary messages, one sign for each label and a local field at each node. `msg G b S c n x` is
the message of the node `x` when the recursion starts from the boundary messages `n` levels below, and
`top G b S c n x` is the half-log-odds at `x` with the boundary at depth `n + 1`.

* `top_sens`: the dependence on the pinned set.
* `top_boundary`: the boundary messages cost at most `√(32 / n)`.
* `top_field`: the local fields cost at most their discounted sum.
* `phi_top_single`: the effect of a single pin.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The free choices in the truncated recursion. -/
structure Choice (V : Type) where
  /-- the boundary messages -/
  bd : List V → ℝ
  /-- the sign of a pinned label -/
  sg : V → Bool
  /-- the local field at a free node -/
  fld : List V → ℝ

/-- The message of a node, with boundary messages `n` levels below. -/
def msg (G : SimpleGraph V) (b : ℝ) (S : Finset V) (c : Choice V) : ℕ → List V → ℝ
  | 0, x => c.bd x
  | _ + 1, [] => 0
  | n + 1, a :: l => if a ∈ S then spin (c.sg a) * Real.artanh b else
      msgf b (c.fld (a :: l) + ∑ y ∈ ch G (a :: l), msg G b S c n (y :: a :: l))

/-- The half-log-odds at a node, ignoring a pin at the node itself. -/
def top (G : SimpleGraph V) (b : ℝ) (S : Finset V) (c : Choice V) (n : ℕ) (x : List V) : ℝ :=
  c.fld x + ∑ y ∈ ch G x, msg G b S c n (y :: x)

theorem msg_of_mem {b : ℝ} {S : Finset V} (c : Choice V) (n : ℕ) {a : V} {l : List V} (h : a ∈ S) :
    msg G b S c (n + 1) (a :: l) = spin (c.sg a) * Real.artanh b := by rw [msg, if_pos h]

theorem msg_of_notMem {b : ℝ} {S : Finset V} (c : Choice V) (n : ℕ) {a : V} {l : List V}
    (h : a ∉ S) : msg G b S c (n + 1) (a :: l) = msgf b (top G b S c n (a :: l)) := by
  rw [msg, if_neg h]; rfl

/-! ### The dependence on the pinned set -/

/-- The indicator that the current vertex changes its pin status. -/
def chg (S S' : Finset V) : List V → ℝ
  | [] => 0
  | a :: _ => if a ∈ S ↔ a ∈ S' then 0 else 1

theorem chg_nonneg (S S' : Finset V) (x : List V) : 0 ≤ chg S S' x := by
  cases x with
  | nil => exact le_rfl
  | cons a l => change (0 : ℝ) ≤ if _ then _ else _; split_ifs <;> norm_num

theorem chg_le_one (S S' : Finset V) (x : List V) : chg S S' x ≤ 1 := by
  cases x with
  | nil => exact zero_le_one
  | cons a l => change (if _ then _ else _) ≤ (1 : ℝ); split_ifs <;> norm_num

theorem inv_bounds (hd : 2 ≤ d) : (2 : ℝ) ≤ d ∧ 0 < (d : ℝ)⁻¹ ∧ (d : ℝ)⁻¹ ≤ 1 / 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨hd', by positivity, by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith⟩

theorem artanh_inv_nonneg (hd : 2 ≤ d) : 0 ≤ Real.artanh (d : ℝ)⁻¹ :=
  Real.artanh_nonneg (inv_bounds hd).2.1.le

theorem spin_abs (a : Bool) : |spin a| = 1 := by cases a <;> simp [spin]

theorem msg_sens (hd : 2 ≤ d) (S S' : Finset V) (c : Choice V) (n : ℕ) : ∀ x,
    |msg G (d : ℝ)⁻¹ S c n x - msg G (d : ℝ)⁻¹ S' c n x| ≤
      2 * Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (chg S S') x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hβ := artanh_inv_nonneg hd
  have hacc : ∀ n x, 0 ≤ acc G (d : ℝ)⁻¹ n (chg S S') x := fun n x =>
    acc_nonneg hb0.le fun _ _ _ => chg_nonneg _ _ _
  induction n with
  | zero => intro x; simp [msg, acc_zero]
  | succ n ih =>
    intro x
    cases x with
    | nil => simp only [msg, sub_zero, abs_zero]; exact mul_nonneg (by linarith) (hacc _ _)
    | cons a l =>
      have hs : 0 ≤ ∑ y ∈ ch G (a :: l), acc G (d : ℝ)⁻¹ n (chg S S') (y :: a :: l) :=
        Finset.sum_nonneg fun _ _ => hacc _ _
      have hdiff : ∀ p q : ℝ, |p| ≤ Real.artanh (d : ℝ)⁻¹ → |q| ≤ Real.artanh (d : ℝ)⁻¹ →
          |p - q| ≤ 2 * Real.artanh (d : ℝ)⁻¹ * (1 + (d : ℝ)⁻¹ *
            ∑ y ∈ ch G (a :: l), acc G (d : ℝ)⁻¹ n (chg S S') (y :: a :: l)) := by
        intro p q hp hq
        have h1 : |p - q| ≤ 2 * Real.artanh (d : ℝ)⁻¹ * 1 := by
          have := abs_sub p q
          linarith
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have := mul_nonneg hb0.le hs
        linarith
      have hp : ∀ s : Bool, |spin s * Real.artanh (d : ℝ)⁻¹| ≤ Real.artanh (d : ℝ)⁻¹ := fun s => by
        rw [abs_mul, spin_abs, one_mul, abs_of_nonneg hβ]
      rw [acc_succ]
      by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ S'
      · rw [msg_of_mem c n h1, msg_of_mem c n h2, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (add_nonneg (chg_nonneg _ _ _) (mul_nonneg hb0.le hs))
      · rw [msg_of_mem c n h1, msg_of_notMem c n h2, show chg S S' (a :: l) = 1 by simp [chg, h1, h2]]
        exact hdiff _ _ (hp _) (abs_msgf_le hb0.le hb _)
      · rw [msg_of_notMem c n h1, msg_of_mem c n h2, show chg S S' (a :: l) = 1 by simp [chg, h1, h2]]
        exact hdiff _ _ (abs_msgf_le hb0.le hb _) (hp _)
      · rw [msg_of_notMem c n h1, msg_of_notMem c n h2,
          show chg S S' (a :: l) = 0 by simp [chg, h1, h2], zero_add]
        refine (msgf_lip hd' _ _).trans ?_
        rw [← mul_assoc, mul_comm (2 * Real.artanh (d : ℝ)⁻¹), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hb0.le
        rw [top, top, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ih _)

/-- Changing the pinned set moves the half-log-odds by at most four times the discounted number of
changed descendants. -/
theorem top_sens (hd : 2 ≤ d) (S S' : Finset V) (c : Choice V) (n : ℕ) (x : List V) :
    |top G (d : ℝ)⁻¹ S c n x - top G (d : ℝ)⁻¹ S' c n x| ≤
      4 * acc G (d : ℝ)⁻¹ (n + 1) (chg S S') x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hβ := artanh_inv_nonneg hd
  have hacc : ∀ y, 0 ≤ acc G (d : ℝ)⁻¹ n (chg S S') y := fun x =>
    acc_nonneg hb0.le fun _ _ _ => chg_nonneg _ _ _
  rw [top, top, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, acc_succ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun y _ => msg_sens hd S S' c n (y :: x)).trans ?_)
  rw [← Finset.mul_sum]
  set s := ∑ y ∈ ch G x, acc G (d : ℝ)⁻¹ n (chg S S') (y :: x)
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => hacc _
  have h1 := mul_le_mul_of_nonneg_right (artanh_le_two_mul hb0.le hb) hs
  linarith [chg_nonneg S S' x]

/-! ### The boundary messages -/

theorem sum_sq_bound {k n : ℕ} (hd : 0 < d) {ι : Type*} (s : Finset ι) (hk : s.card = k) (hkd : k ≤ d)
    (f : ι → ℝ) (hf : ∀ i ∈ s, (d * |f i|) ^ 2 * n ≤ 32) : (∑ i ∈ s, f i) ^ 2 * n ≤ 32 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hk' : (s.card : ℝ) ≤ d := by rw [hk]; exact_mod_cast hkd
  have h2 : ∀ i ∈ s, f i ^ 2 * n ≤ 32 / (d : ℝ) ^ 2 := fun i hi => by
    rw [le_div_iff₀ (by positivity)]
    have := hf i hi
    rw [mul_pow, sq_abs] at this
    linarith
  have h3 : (∑ i ∈ s, f i ^ 2) * n ≤ s.card * (32 / (d : ℝ) ^ 2) := by
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ h2
  have hc0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc (∑ i ∈ s, f i) ^ 2 * n ≤ (s.card * ∑ i ∈ s, f i ^ 2) * n :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
    _ = s.card * ((∑ i ∈ s, f i ^ 2) * n) := by ring
    _ ≤ s.card * (s.card * (32 / (d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h3 hc0
    _ ≤ d * (d * (32 / (d : ℝ) ^ 2)) := by gcongr
    _ = 32 := by field_simp

theorem msg_boundary (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (bd bd' : List V → ℝ) (sg : V → Bool) (fld : List V → ℝ) (n : ℕ) : ∀ x, IsNode G x → 2 ≤ x.length →
    (d * |msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - msg G (d : ℝ)⁻¹ S ⟨bd', sg, fld⟩ n x|) ^ 2 * n ≤ 32 := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  induction n with
  | zero => intro x _ _; simp
  | succ n ih =>
    intro x hx h2
    match x, hx, h2 with
    | a :: l, hx, h2 =>
      by_cases h : a ∈ S
      · rw [msg_of_mem _ n h, msg_of_mem _ n h]; simp
      · rw [msg_of_notMem _ n h, msg_of_notMem _ n h, Nat.cast_succ]
        refine contract_step (by positivity) ?_ (msgf_cubic hd' _ _) ?_
        · have h3 := abs_msgf_le hb0.le hb (top G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n (a :: l))
          have h4 := abs_msgf_le hb0.le hb (top G (d : ℝ)⁻¹ S ⟨bd', sg, fld⟩ n (a :: l))
          have h5 := artanh_le_two_mul hb0.le hb
          have h6 := (abs_sub (msgf (d : ℝ)⁻¹ (top G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n (a :: l)))
            (msgf (d : ℝ)⁻¹ (top G (d : ℝ)⁻¹ S ⟨bd', sg, fld⟩ n (a :: l)))).trans (add_le_add h3 h4)
          calc _ ≤ (d : ℝ) * (4 * (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ = 4 := by field_simp
        rw [top, top, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sq_abs]
        exact sum_sq_bound (by omega) _ rfl (card_ch_le hG hx h2) _ fun y hy =>
          ih _ (hx.cons hy) (by rw [List.length_cons]; omega)

/-- The boundary messages change the half-log-odds by at most `√(32 / n)`. -/
theorem top_boundary (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (bd bd' : List V → ℝ) (sg : V → Bool) (fld : List V → ℝ) {n : ℕ} (hn : 0 < n) {x : List V}
    (hx : IsNode G x) (h2 : 2 ≤ x.length) {e : ℝ} (he0 : 0 ≤ e) (he : 32 ≤ e ^ 2 * n) :
    |top G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - top G (d : ℝ)⁻¹ S ⟨bd', sg, fld⟩ n x| ≤ e := by
  rw [top, top, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have h := sum_sq_bound (n := n) (by omega) _ rfl (card_ch_le hG hx h2)
    (fun y => msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n (y :: x) - msg G (d : ℝ)⁻¹ S ⟨bd', sg, fld⟩ n (y :: x))
    fun y hy => msg_boundary hd hG S bd bd' sg fld n _ (hx.cons hy) (by rw [List.length_cons]; omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right (h.trans he) hn') he0

/-! ### The local fields -/

theorem field_aux (hd : 2 ≤ d) (S : Finset V) (bd : List V → ℝ) (sg : V → Bool)
    (fld fld' : List V → ℝ) (n : ℕ) :
    (∀ x, |msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld'⟩ n x| ≤
      (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (fun y => |fld y - fld' y|) x) ∧
    ∀ x, |top G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - top G (d : ℝ)⁻¹ S ⟨bd, sg, fld'⟩ n x| ≤
      acc G (d : ℝ)⁻¹ (n + 1) (fun y => |fld y - fld' y|) x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  have hstep : ∀ n, (∀ x, |msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x -
      msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld'⟩ n x| ≤
      (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (fun y => |fld y - fld' y|) x) →
      ∀ x, |top G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - top G (d : ℝ)⁻¹ S ⟨bd, sg, fld'⟩ n x| ≤
        acc G (d : ℝ)⁻¹ (n + 1) (fun y => |fld y - fld' y|) x := by
    intro n h x
    rw [top, top, acc_succ, add_sub_add_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => h _)
  have hmsg : ∀ x, |msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld⟩ n x - msg G (d : ℝ)⁻¹ S ⟨bd, sg, fld'⟩ n x| ≤
      (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (fun y => |fld y - fld' y|) x := by
    induction n with
    | zero => intro x; simp [msg, acc_zero]
    | succ n ih =>
      intro x
      have h0 : 0 ≤ (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (n + 1) (fun y => |fld y - fld' y|) x :=
        mul_nonneg hb0.le (acc_nonneg hb0.le fun _ _ _ => abs_nonneg _)
      cases x with
      | nil => simpa [msg] using h0
      | cons a l =>
        by_cases h : a ∈ S
        · rw [msg_of_mem _ n h, msg_of_mem _ n h]; simpa using h0
        · rw [msg_of_notMem _ n h, msg_of_notMem _ n h]
          exact (msgf_lip hd' _ _).trans (mul_le_mul_of_nonneg_left (hstep n ih _) hb0.le)
  exact ⟨hmsg, hstep n hmsg⟩

/-! ### The sign symmetry -/

/-- The choice with all signs reversed. -/
def Choice.neg (c : Choice V) : Choice V := ⟨fun x => -c.bd x, fun v => !c.sg v, fun x => -c.fld x⟩

theorem msg_neg (hd : 2 ≤ d) (S : Finset V) (c : Choice V) (n : ℕ) : ∀ x,
    msg G (d : ℝ)⁻¹ S c.neg n x = -msg G (d : ℝ)⁻¹ S c n x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    cases x with
    | nil => simp [msg]
    | cons a l =>
      by_cases h : a ∈ S
      · rw [msg_of_mem _ n h, msg_of_mem _ n h]
        have : spin (c.neg.sg a) = -spin (c.sg a) := by
          change spin (!c.sg a) = _; cases c.sg a <;> simp [spin]
        rw [this]; ring
      · rw [msg_of_notMem _ n h, msg_of_notMem _ n h, ← msgf_neg hb0.le hb]
        congr 1
        rw [top, top, neg_add, ← Finset.sum_neg_distrib]
        exact congrArg₂ _ rfl (Finset.sum_congr rfl fun y _ => ih _)

theorem top_neg (hd : 2 ≤ d) (S : Finset V) (c : Choice V) (n : ℕ) (x : List V) :
    top G (d : ℝ)⁻¹ S c.neg n x = -top G (d : ℝ)⁻¹ S c n x := by
  rw [top, top, neg_add, ← Finset.sum_neg_distrib]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun y _ => msg_neg hd S c n _)

/-! ### A single positive pin without fields -/

theorem msg_pos (hd : 2 ≤ d) {z : V} {sg : V → Bool} (hz : sg z = true) (n : ℕ) : ∀ x,
    0 ≤ msg G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n x := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  induction n with
  | zero => intro x; exact le_rfl
  | succ n ih =>
    intro x
    cases x with
    | nil => exact le_rfl
    | cons a l =>
      by_cases h : a ∈ ({z} : Finset V)
      · rw [msg_of_mem _ n h]
        have : sg a = true := by rw [Finset.mem_singleton.1 h]; exact hz
        simp only [this, spin, if_true, one_mul]
        exact artanh_inv_nonneg hd
      · rw [msg_of_notMem _ n h]
        refine msgf_nonneg hb0.le ?_
        rw [top, zero_add]
        exact Finset.sum_nonneg fun y _ => ih _

theorem top_ge_msg (hd : 2 ≤ d) {z : V} {sg : V → Bool} (hz : sg z = true) (n : ℕ) {x : List V} {y : V}
    (hy : y ∈ ch G x) : msg G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n (y :: x) ≤
      top G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n x := by
  rw [top, zero_add]
  exact Finset.single_le_sum (f := fun y =>
    msg G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n (y :: x)) (fun y _ => msg_pos hd hz n _) hy

theorem tanh_msg_ge (hd : 2 ≤ d) {z : V} {sg : V → Bool} (hz : sg z = true) (n : ℕ) :
    ∀ (l : ℕ) (x : List V) (t : List V), l < n → z :: t ∈ desc G l x →
      ((d : ℝ)⁻¹) ^ (l + 1) ≤
        Real.tanh (msg G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n x) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  induction n with
  | zero => intro l x t h; omega
  | succ n ih =>
    intro l x t hl hy
    cases x with
    | nil => cases l <;> simp [desc, ch] at hy
    | cons a s =>
      by_cases h : a ∈ ({z} : Finset V)
      · rw [msg_of_mem _ n h]
        have : sg a = true := by rw [Finset.mem_singleton.1 h]; exact hz
        simp only [this, spin, if_true, one_mul]
        rw [Real.tanh_artanh ⟨by linarith, by linarith⟩]
        calc ((d : ℝ)⁻¹) ^ (l + 1) ≤ ((d : ℝ)⁻¹) ^ 1 :=
              pow_le_pow_of_le_one hb0.le (by linarith) (by omega)
          _ = _ := pow_one _
      · rw [msg_of_notMem _ n h, tanh_msgf hb0.le hb, pow_succ, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hb0.le
        cases l with
        | zero =>
          simp only [desc, Finset.mem_singleton, List.cons.injEq] at hy
          exact absurd (Finset.mem_singleton.2 hy.1.symm) h
        | succ l =>
          simp only [desc, Finset.mem_biUnion] at hy
          obtain ⟨c, hc, hy⟩ := hy
          exact (ih l _ t (by omega) hy).trans (tanh_mono' (top_ge_msg hd hz n hc))

theorem tanh_top_ge (hd : 2 ≤ d) {z : V} {sg : V → Bool} (hz : sg z = true) {n l : ℕ} (h1 : 1 ≤ l)
    (hl : l ≤ n) {x t : List V} (hy : z :: t ∈ desc G l x) :
    ((d : ℝ)⁻¹) ^ l ≤ Real.tanh (top G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, sg, fun _ => 0⟩ n x) := by
  obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp only [desc, Finset.mem_biUnion] at hy
  obtain ⟨c, hc, hy⟩ := hy
  exact (tanh_msg_ge hd hz n l _ t (by omega) hy).trans (tanh_mono' (top_ge_msg hd hz n hc))

/-! ### A single pin in general -/

/-- The choices allowed in the truncated recursion. -/
structure Adm (G : SimpleGraph V) (d : ℕ) (r : ℝ) (c : Choice V) : Prop where
  bd_le : ∀ x, |c.bd x| ≤ Real.artanh (d : ℝ)⁻¹
  fld_le : ∀ x, IsNode G x → 2 ≤ x.length → |c.fld x| ≤ Real.artanh (d : ℝ)⁻¹ * defi d G x + r

theorem Adm.neg {r : ℝ} {c : Choice V} (h : Adm G d r c) : Adm G d r c.neg :=
  ⟨fun x => by simpa [Choice.neg] using h.bd_le x,
    fun x hx h2 => by simpa [Choice.neg] using h.fld_le x hx h2⟩

theorem acc_field_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {r : ℝ} (hr : 0 ≤ r) {c : Choice V}
    (hc : Adm G d r c) (n : ℕ) {x : List V} (hx : IsNode G x) (h2 : 2 ≤ x.length) :
    acc G (d : ℝ)⁻¹ n (fun y => |c.fld y|) x ≤
      Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (defi d G) x + r * n := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  calc acc G (d : ℝ)⁻¹ n (fun y => |c.fld y|) x
      ≤ acc G (d : ℝ)⁻¹ n (fun y => Real.artanh (d : ℝ)⁻¹ * defi d G y + r * 1) x := by
        refine acc_mono hb0.le fun k y hy => ?_
        rw [mul_one]
        exact hc.fld_le y (isNode_of_mem_desc hx hy) (by rw [(suffix_of_mem_desc hy).2]; omega)
    _ = Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ n (defi d G) x +
          r * acc G (d : ℝ)⁻¹ n (fun _ => 1) x := by rw [acc_add, acc_mul, acc_mul n r fun _ => 1]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (acc_le_of_le_one (by omega) hG n (fun _ => le_rfl) hx h2) hr)

/-- **The effect of one pin.** The factor at a nonroot node with a pinned descendant at depth `l` is close to
`phi b (b ^ l)`, up to the missing children, the fields and the boundary. -/
theorem phi_top_single (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {r : ℝ} (hr : 0 ≤ r) {c : Choice V}
    (hc : Adm G d r c) {n l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ n) {x t : List V} {z : V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) (hy : z :: t ∈ desc G l x) {e : ℝ} (he0 : 0 ≤ e) (he : 32 ≤ e ^ 2 * n) :
    phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ {z} c n x)) ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) +
      4 * (e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x + r * (n + 1))) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  wlog hz : c.sg z = true generalizing c
  · have h := this hc.neg (by simpa [Choice.neg] using hz)
    rwa [top_neg hd, Real.tanh_neg, phi_neg] at h
  set c0 : Choice V := ⟨fun _ => 0, c.sg, fun _ => 0⟩ with hc0
  have s1 : |top G (d : ℝ)⁻¹ {z} c n x - top G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, c.sg, c.fld⟩ n x| ≤ e :=
    top_boundary hd hG {z} c.bd (fun _ => 0) c.sg c.fld (by omega) hx h2 he0 he
  have s2 := (field_aux (G := G) hd {z} (fun _ => 0) c.sg c.fld (fun _ => 0) n).2 x
  simp only [sub_zero] at s2
  have s3 := acc_field_le hd hG hr hc (n + 1) hx h2
  push_cast at s3
  have s4 : |top G (d : ℝ)⁻¹ {z} c n x - top G (d : ℝ)⁻¹ {z} c0 n x| ≤
      e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x + r * (n + 1)) :=
    (abs_sub_le _ _ _).trans (add_le_add s1 (s2.trans s3))
  have s5 := phi_lip hb0.le hb (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c n x)).le
    (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c0 n x)).le
  have s6 := tanh_lip (top G (d : ℝ)⁻¹ {z} c n x) (top G (d : ℝ)⁻¹ {z} c0 n x)
  have s7 := tanh_top_ge hd hz h1 hl hy
  have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  have hp1 : ((d : ℝ)⁻¹) ^ l ≤ 1 := pow_le_one₀ hb0.le (by linarith)
  have s8 := phi_anti hb0.le hb (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c0 n x)).le
    (by rwa [abs_of_nonneg hp0]) (pow_le_pow_left₀ hp0 s7 2)
  have s9 := (abs_le.1 s5).2
  linarith

end CriticalMixing.IsingUpper.Influence
