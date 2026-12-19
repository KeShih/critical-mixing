import CriticalMixing.HardCore.Upper.Density
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The derivative of the remaining entropy in the reveal probability

Revealing one more site `i` lowers the expected remaining entropy by the mean of the Bernoulli
divergence `D(q_i ‖ p_i)`, by the chain rule. The expectation over a random set of density `t` is
differentiated site by site.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Split a sum over all sets according to the membership of `i`. -/
theorem sum_split (i : V) (f : Finset V → ℝ) :
    ∑ S : Finset V, f S = ∑ S ∈ (univ.erase i).powerset, (f S + f (insert i S)) := by
  have h := Finset.sum_powerset_insert (Finset.notMem_erase i (univ : Finset V)) f
  rw [Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ] at h
  rw [h, Finset.sum_add_distrib]

theorem notMem_of_mem_split {i : V} {S : Finset V} (hS : S ∈ (univ.erase i).powerset) : i ∉ S :=
  fun h => by simpa using (Finset.mem_powerset.1 hS) h

/-- The derivative of an expectation over a random set of density `t`. -/
theorem hasDerivAt_sum_bern (g : Finset V → ℝ) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (fun s => ∑ S : Finset V, bern s univ S * g S)
      ((∑ S : Finset V, bern t univ S * ∑ i, (g (insert i S) - g S)) / (1 - t)) t := by
  let P : V → Finset V → ℝ := fun i S => ∏ j ∈ univ.erase i, if j ∈ S then t else 1 - t
  have h1 : ∀ S : Finset V, HasDerivAt (fun s => bern s univ S)
      (∑ i, P i S * if i ∈ S then 1 else -1) t := by
    intro S
    have := HasDerivAt.fun_finsetProd (u := (univ : Finset V))
      (f := fun (v : V) (s : ℝ) => if v ∈ S then s else 1 - s)
      (f' := fun v => if v ∈ S then 1 else -1) (x := t) (fun v _ => by
        by_cases hv : v ∈ S
        · simpa [hv] using hasDerivAt_id' t
        · simpa [hv] using (hasDerivAt_id' t).const_sub 1)
    simpa only [bern, P, smul_eq_mul] using this
  refine (HasDerivAt.fun_sum fun S _ => (h1 S).mul_const (g S)).congr_deriv ?_
  have ht' : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_split i, sum_split i]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := notMem_of_mem_split hS
  have e1 : P i (insert i S) = P i S := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ i := (Finset.mem_erase.1 hj).1
    simp [this]
  have e2 : bern t univ S = (1 - t) * P i S := by
    rw [bern, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i), ite_eq_right hi]
  rw [e1, e2]
  simp only [hi, ite_false, Finset.mem_insert_self, ite_true, Finset.insert_idem, sub_self, mul_zero,
    zero_div, add_zero]
  field_simp
  ring

/-- The part of the mass on which `i` is occupied. -/
def massOn (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) : ℝ :=
  ∑ X, if X i = true then p X * lik r Y X else 0

/-- The part of the mass on which `i` is vacant. -/
def massOff (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) : ℝ :=
  ∑ X, if X i = true then 0 else p X * lik r Y X

theorem massOn_add_massOff (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) :
    massOn p r Y i + massOff p r Y i = mass p r Y := by
  rw [massOn, massOff, mass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp

theorem massOn_nonneg {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (r : ℝ) (Y : Rec V) (i : V) :
    0 ≤ massOn p r Y i := Finset.sum_nonneg fun X _ => by
  split_ifs
  · exact mul_nonneg (hp X) (lik_nonneg r Y X)
  · exact le_rfl

theorem massOff_nonneg {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (r : ℝ) (Y : Rec V) (i : V) :
    0 ≤ massOff p r Y i := Finset.sum_nonneg fun X _ => by
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hp X) (lik_nonneg r Y X)

theorem occ_post (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i : V) :
    occ (post p r Y) i = massOn p r Y i / mass p r Y := by
  rw [occ_eq_sum, massOn, Finset.sum_div]
  exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp [post_eq]

theorem term_abs {ν μ : (V → Bool) → ℝ} (hs : ∀ X, μ X = 0 → ν X = 0) {r : ℝ} {Y : Rec V}
    {X : V → Bool} (h : μ X * lik r Y X = 0) : ν X * lik r Y X = 0 := by
  rcases mul_eq_zero.1 h with h0 | h0
  · rw [hs X h0, zero_mul]
  · rw [h0, mul_zero]

theorem massOn_abs {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hs : ∀ X, μ X = 0 → ν X = 0)
    (r : ℝ) (Y : Rec V) (i : V) (h : massOn μ r Y i = 0) : massOn ν r Y i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => by
    split_ifs
    · exact mul_nonneg (hμ X) (lik_nonneg r Y X)
    · exact le_rfl).1 h
  refine Finset.sum_eq_zero fun X hX => ?_
  have := hz X hX
  by_cases hi : X i = true
  · rw [ite_eq_left hi] at this ⊢; exact term_abs hs this
  · rw [ite_eq_right hi]

theorem massOff_abs {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hs : ∀ X, μ X = 0 → ν X = 0)
    (r : ℝ) (Y : Rec V) (i : V) (h : massOff μ r Y i = 0) : massOff ν r Y i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hμ X) (lik_nonneg r Y X)).1 h
  refine Finset.sum_eq_zero fun X hX => ?_
  have := hz X hX
  by_cases hi : X i = true
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi] at this ⊢; exact term_abs hs this

theorem mass_abs {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hs : ∀ X, μ X = 0 → ν X = 0)
    (r : ℝ) (Y : Rec V) (h : mass μ r Y = 0) : mass ν r Y = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    fun X _ => mul_nonneg (hμ X) (lik_nonneg r Y X)).1 h
  exact Finset.sum_eq_zero fun X hX => term_abs hs (hz X hX)

/-- The chain rule for a binary split of two masses. -/
theorem berKL_split {a₁ a₀ b₁ b₀ : ℝ} (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀) (hb₁ : 0 ≤ b₁) (hb₀ : 0 ≤ b₀)
    (h₁ : b₁ = 0 → a₁ = 0) (h₀ : b₀ = 0 → a₀ = 0) :
    (a₁ + a₀) * berKL (a₁ / (a₁ + a₀)) (b₁ / (b₁ + b₀)) =
      a₁ * Real.log (a₁ / b₁) + a₀ * Real.log (a₀ / b₀) -
        (a₁ + a₀) * Real.log ((a₁ + a₀) / (b₁ + b₀)) := by
  rcases (add_nonneg ha₁ ha₀).eq_or_lt with hA | hA
  · have e1 : a₁ = 0 := by linarith
    have e0 : a₀ = 0 := by linarith
    simp [e1, e0]
  have hB : 0 < b₁ + b₀ := by
    refine (add_nonneg hb₁ hb₀).lt_of_ne fun h => hA.ne' ?_
    rw [h₁ (by linarith), h₀ (by linarith), add_zero]
  have q0 : 1 - a₁ / (a₁ + a₀) = a₀ / (a₁ + a₀) := by field_simp; ring
  have p0 : 1 - b₁ / (b₁ + b₀) = b₀ / (b₁ + b₀) := by field_simp; ring
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (b = 0 → a = 0) →
      (a₁ + a₀) * (a / (a₁ + a₀) * Real.log (a / (a₁ + a₀) / (b / (b₁ + b₀)))) =
        a * Real.log (a / b) - a * Real.log ((a₁ + a₀) / (b₁ + b₀)) := by
    intro a b ha hb hab
    rcases ha.eq_or_lt with h | h
    · simp [← h]
    · have hb' : 0 < b := hb.lt_of_ne fun h' => h.ne' (hab h'.symm)
      have e : a / (a₁ + a₀) / (b / (b₁ + b₀)) = a / b / ((a₁ + a₀) / (b₁ + b₀)) := by field_simp
      rw [e, Real.log_div (by positivity) (by positivity)]
      field_simp
  simp only [berKL, Shared.bernKL]
  rw [q0, p0, mul_add, key a₁ b₁ ha₁ hb₁ h₁, key a₀ b₀ ha₀ hb₀ h₀]
  ring

theorem mass_mul_berKL {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (Y : Rec V) (i : V) :
    mass ν r Y * berKL (occ (post ν r Y) i) (occ (post μ r Y) i) =
      massOn ν r Y i * Real.log (massOn ν r Y i / massOn μ r Y i) +
        massOff ν r Y i * Real.log (massOff ν r Y i / massOff μ r Y i) -
          mass ν r Y * Real.log (mass ν r Y / mass μ r Y) := by
  rw [occ_post, occ_post, ← massOn_add_massOff ν r Y i, ← massOn_add_massOff μ r Y i]
  exact berKL_split (massOn_nonneg hν r Y i) (massOff_nonneg hν r Y i) (massOn_nonneg hμ r Y i)
    (massOff_nonneg hμ r Y i) (massOn_abs hμ hs r Y i) (massOff_abs hμ hs r Y i)

/-! ### Records with one more revealed site -/

theorem filter_insert_on {S O : Finset V} {i : V} (hS : i ∉ S) (hO : i ∉ O) (X : V → Bool) :
    (insert i S).filter (fun v => X v = true) = insert i O ↔
      X i = true ∧ S.filter (fun v => X v = true) = O := by
  have hi : i ∉ S.filter fun v => X v = true := fun h => hS (Finset.mem_filter.1 h).1
  rw [Finset.filter_insert]
  by_cases h : X i = true
  · rw [ite_eq_left h]
    refine ⟨fun e => ⟨h, ?_⟩, fun e => by rw [e.2]⟩
    rw [← Finset.erase_insert hi, e, Finset.erase_insert hO]
  · rw [ite_eq_right h]
    exact ⟨fun e => absurd (e ▸ Finset.mem_insert_self i O) hi, fun e => absurd e.1 h⟩

theorem filter_insert_off {S O : Finset V} {i : V} (hO : i ∉ O) (X : V → Bool) :
    (insert i S).filter (fun v => X v = true) = O ↔
      X i ≠ true ∧ S.filter (fun v => X v = true) = O := by
  rw [Finset.filter_insert]
  by_cases h : X i = true
  · rw [ite_eq_left h]
    exact ⟨fun e => absurd (e ▸ Finset.mem_insert_self i _) hO, fun e => absurd h e.1⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩

theorem mass_insert_on (p : (V → Bool) → ℝ) (r : ℝ) {S O : Finset V} (R : Finset V) {i : V}
    (hS : i ∉ S) (hO : i ∉ O) :
    mass p r ⟨insert i S, insert i O, R⟩ = massOn p r ⟨S, O, R⟩ i := by
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [lik, Compat, filter_insert_on hS hO X]
  by_cases h : X i = true <;> simp [h]

theorem mass_insert_off (p : (V → Bool) → ℝ) (r : ℝ) {S O : Finset V} (R : Finset V) {i : V}
    (hO : i ∉ O) : mass p r ⟨insert i S, O, R⟩ = massOff p r ⟨S, O, R⟩ i := by
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [lik, Compat, filter_insert_off hO X]
  by_cases h : X i = true <;> simp [h]

theorem mass_eq_zero_of_mem (p : (V → Bool) → ℝ) (r : ℝ) {S O : Finset V} (R : Finset V) {i : V}
    (hS : i ∉ S) (hO : i ∈ O) : mass p r ⟨S, O, R⟩ = 0 := by
  refine Finset.sum_eq_zero fun X _ => ?_
  have hc : ¬Compat (⟨S, O, R⟩ : Rec V) X := fun h => by
    have h1 : (S.filter fun v => X v = true) = O := h.1
    rw [← h1] at hO
    exact hS (Finset.mem_filter.1 hO).1
  rw [lik, ite_eq_right hc, mul_zero]

/-- The value of a revealed site is known. -/
theorem occ_post_of_mem (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) {i : V} (hi : i ∈ Y.S)
    (hp : mass p r Y ≠ 0) : occ (post p r Y) i = if i ∈ Y.O then 1 else 0 := by
  rw [occ_post, div_eq_iff hp, ite_mul, one_mul, zero_mul]
  split_ifs with hO
  · refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hX : X i = true
    · rw [ite_eq_left hX]
    · have hc : ¬Compat Y X := fun h => by
        rw [← h.1] at hO; exact hX (Finset.mem_filter.1 hO).2
      rw [ite_eq_right hX, lik, ite_eq_right hc, mul_zero]
  · refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hX : X i = true
    · have hc : ¬Compat Y X := fun h => hO (h.1 ▸ Finset.mem_filter.2 ⟨hi, hX⟩)
      rw [ite_eq_left hX, lik, ite_eq_right hc, mul_zero]
    · rw [ite_eq_right hX]

theorem mass_mul_berKL_of_mem {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (Y : Rec V) {i : V} (hi : i ∈ Y.S) :
    mass ν r Y * berKL (occ (post ν r Y) i) (occ (post μ r Y) i) = 0 := by
  by_cases h0 : mass ν r Y = 0
  · rw [h0, zero_mul]
  rw [occ_post_of_mem ν r Y hi h0, occ_post_of_mem μ r Y hi fun h => h0 (mass_abs hμ hs r Y h)]
  split_ifs <;> simp [Shared.bernKL]

/-- **The chain rule**: one more reveal adds the mean Bernoulli divergence to the entropy of the
record. -/
theorem recKL_insert {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (S : Finset V) (i : V) :
    recKL ν μ r (insert i S) - recKL ν μ r S =
      sumOR r S fun Y => mass ν r Y * berKL (occ (post ν r Y) i) (occ (post μ r Y) i) := by
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi, sub_self]
    refine (Finset.sum_eq_zero fun O _ => Finset.sum_eq_zero fun R _ => ?_).symm
    beta_reduce
    rw [mass_mul_berKL_of_mem hμ hs r ⟨S, O, R⟩ hi, mul_zero]
  · simp only [recKL, sumOR]
    rw [sum_split i, sum_split i, sum_split i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO : i ∉ O := notMem_of_mem_split hO
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    have z : ∀ p : (V → Bool) → ℝ, mass p r ⟨S, insert i O, R⟩ = 0 := fun p =>
      mass_eq_zero_of_mem p r R hi (Finset.mem_insert_self i O)
    rw [mass_mul_berKL hμ hν hs, z, mass_insert_on ν r R hi hO, mass_insert_on μ r R hi hO,
      mass_insert_off ν r R hO, mass_insert_off μ r R hO]
    ring

/-- The partial derivative in the reveal probability. -/
theorem _root_.CriticalMixing.HardCoreUpper.revealDerivative : RevealDerivative := by
  intro V _ _ ν μ hμ hν t r _ ht _
  have hs := hν.supp
  simp only [Frem_eq hμ.nonneg hν.nonneg hs]
  refine ((hasDerivAt_sum_bern (recKL ν μ r) ht.ne).const_sub _).congr_deriv ?_
  rw [recE_eq, neg_div]
  congr 2
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  simp only [recKL_insert hμ.nonneg hν.nonneg hs, Finset.mul_sum, sumOR_sum]

end CriticalMixing.HardCoreUpper.Records
