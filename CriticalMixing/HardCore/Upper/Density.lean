import CriticalMixing.HardCore.Upper.Interfaces

/-!
# The density of the record and the remaining entropy

For a record `Y = (S, O, R)` the probability under `ν` is `bern t S (e^r - 1)^#R mass ν r Y`, where
`mass ν r Y = ∑_X ν X lik r Y X`. Hence the expected remaining entropy equals the initial entropy minus
the relative entropy `∑ (e^r - 1)^#R mass ν log (mass ν / mass μ)` of the two record laws.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_finset_prod (f g : V → ℝ) :
    ∑ E : Finset V, ∏ v, (if v ∈ E then f v else g v) = ∏ v, (f v + g v) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

theorem sum_bern (q : ℝ) : ∑ E : Finset V, bern q univ E = 1 := by
  simp only [bern]
  rw [sum_finset_prod (fun _ => q) fun _ => 1 - q]
  simp

theorem bern_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : Finset V) : 0 ≤ bern q A B :=
  Finset.prod_nonneg fun v _ => by split_ifs <;> linarith

/-- The number of occupied sites. -/
def size (X : V → Bool) : ℕ := (univ.filter fun v => X v = true).card

/-- The law of the reports of a fixed configuration. -/
theorem sum_reports (r : ℝ) (X : V → Bool) (g : Finset V → ℝ) :
    ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E * g (E.filter fun v => X v = true) =
      ∑ R : Finset V, (if ∀ v ∈ R, X v = true then
        (Real.exp r - 1) ^ R.card * Real.exp (-r * size X) else 0) * g R := by
  set q := 1 - Real.exp (-r) with hq
  have hcoef : ∀ R : Finset V,
      ∑ E : Finset V, (if (E.filter fun v => X v = true) = R then bern q univ E else 0) =
        if ∀ v ∈ R, X v = true then (Real.exp r - 1) ^ R.card * Real.exp (-r * size X) else 0 := by
    intro R
    have e1 : ∀ E : Finset V,
        (if (E.filter fun v => X v = true) = R then bern q univ E else 0) =
          ∏ v, (if v ∈ E then (if (X v = true ↔ v ∈ R) then q else 0)
            else if v ∈ R then 0 else 1 - q) := by
      intro E
      split_ifs with h
      · refine Finset.prod_congr rfl fun v _ => ?_
        have hv : (v ∈ E ∧ X v = true) ↔ v ∈ R := by rw [← h]; simp
        by_cases h1 : v ∈ E <;> by_cases h2 : X v = true <;> by_cases h3 : v ∈ R <;>
          simp_all
      · obtain ⟨v, hv⟩ : ∃ v, ¬((v ∈ E ∧ X v = true) ↔ v ∈ R) := by
          by_contra hc
          push Not at hc
          exact h (by ext v; simpa using hc v)
        refine (Finset.prod_eq_zero (Finset.mem_univ v) ?_).symm
        by_cases h1 : v ∈ E <;> by_cases h2 : X v = true <;> by_cases h3 : v ∈ R <;>
          simp_all
    simp only [e1]
    rw [sum_finset_prod]
    split_ifs with h
    · have e2 : (Real.exp r - 1) ^ R.card * Real.exp (-r * size X) =
          ∏ v, ((if v ∈ R then Real.exp r - 1 else 1) *
            (if X v = true then Real.exp (-r) else 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
        simp only [Finset.prod_const_one, mul_one, Finset.prod_const, size]
        rw [← Real.exp_natCast_mul, mul_comm (-r)]
        congr 3
        ext; simp
      rw [e2]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hee : (Real.exp r - 1) * Real.exp (-r) = q := by
        rw [sub_mul, ← Real.exp_add]; simp [hq]
      by_cases h2 : X v = true <;> by_cases h3 : v ∈ R
      · simp [h2, h3, hee]
      · simp [h2, h3, hq]
      · exact absurd (h v h3) h2
      · simp [h2, h3]
    · push Not at h
      obtain ⟨v, hv, hX⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, hX])
  simp only [← hcoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_eq_single (E.filter fun v => X v = true)]
  · simp
  · intro R _ hR; simp [Ne.symm hR]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The unnormalized probability of a record under `p`. -/
def mass (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) : ℝ := ∑ X, p X * lik r Y X

theorem lik_nonneg (r : ℝ) (Y : Rec V) (X : V → Bool) : 0 ≤ lik r Y X := by
  unfold lik; split_ifs <;> positivity

theorem mass_nonneg {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (r : ℝ) (Y : Rec V) :
    0 ≤ mass p r Y := Finset.sum_nonneg fun X _ => mul_nonneg (hp X) (lik_nonneg r Y X)

theorem post_eq (p : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (X : V → Bool) :
    post p r Y X = p X * lik r Y X / mass p r Y := rfl

/-- The sum over the occupied parts and the reported sets, with the report weights. -/
def sumOR (r : ℝ) (S : Finset V) (f : Rec V → ℝ) : ℝ :=
  ∑ O : Finset V, ∑ R : Finset V, (Real.exp r - 1) ^ R.card * f ⟨S, O, R⟩

theorem sum_obs (r : ℝ) (X : V → Bool) (S : Finset V) (f : Rec V → ℝ) :
    ∑ E : Finset V, bern (1 - Real.exp (-r)) univ E * f (obs X S E) =
      sumOR r S fun Y => lik r Y X * f Y := by
  have h := sum_reports r X fun R => f ⟨S, S.filter fun v => X v = true, R⟩
  simp only [obs, sumOR]
  rw [h]
  symm
  rw [Finset.sum_eq_single (S.filter fun v => X v = true)]
  · refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : ∀ v ∈ R, X v = true
    · have hc : Compat (⟨S, S.filter fun v => X v = true, R⟩ : Rec V) X := ⟨rfl, hR⟩
      simp only [lik, ite_eq_left hc, ite_eq_left hR, size]; ring
    · have hc : ¬Compat (⟨S, S.filter fun v => X v = true, R⟩ : Rec V) X := fun h => hR h.2
      simp only [lik, ite_eq_right hc, ite_eq_right hR]; ring
  · intro O _ hO
    refine Finset.sum_eq_zero fun R _ => ?_
    simp [lik, Compat, Ne.symm hO]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sumOR_lik (r : ℝ) (X : V → Bool) (S : Finset V) :
    sumOR r S (fun Y => lik r Y X) = 1 := by
  have h := sum_obs r X S fun _ => 1
  simp only [mul_one] at h
  rw [← h, sum_bern]

theorem sumOR_sum {ι : Type} (s : Finset ι) (r : ℝ) (S : Finset V) (f : ι → Rec V → ℝ) :
    sumOR r S (fun Y => ∑ i ∈ s, f i Y) = ∑ i ∈ s, sumOR r S (f i) := by
  simp only [sumOR, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [Finset.sum_comm]

theorem sumOR_mul (c r : ℝ) (S : Finset V) (f : Rec V → ℝ) :
    sumOR r S (fun Y => c * f Y) = c * sumOR r S f := by
  simp only [sumOR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sumOR_sub (r : ℝ) (S : Finset V) (f g : Rec V → ℝ) :
    sumOR r S (fun Y => f Y - g Y) = sumOR r S f - sumOR r S g := by
  simp only [sumOR, mul_sub, Finset.sum_sub_distrib]

/-- **The density of the record.** -/
theorem recE_eq (ν : (V → Bool) → ℝ) (t r : ℝ) (f : Rec V → ℝ) :
    recE ν t r f = ∑ S : Finset V, bern t univ S * sumOR r S fun Y => mass ν r Y * f Y := by
  simp only [recE, sum_obs, mass, Finset.sum_mul, sumOR_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun X _ => ?_
  have : (fun Y => ν X * lik r Y X * f Y) = fun Y => ν X * (lik r Y X * f Y) := by
    funext Y; ring
  rw [this, sumOR_mul]; ring

/-- The relative entropy of the two record laws, given the revealed set. -/
def recKL (ν μ : (V → Bool) → ℝ) (r : ℝ) (S : Finset V) : ℝ :=
  sumOR r S fun Y => mass ν r Y * Real.log (mass ν r Y / mass μ r Y)

theorem mass_mul_kl {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (r : ℝ) (Y : Rec V) :
    mass ν r Y * kl (post ν r Y) (post μ r Y) =
      ∑ X, ν X * Real.log (ν X / μ X) * lik r Y X -
        mass ν r Y * Real.log (mass ν r Y / mass μ r Y) := by
  rcases (mass_nonneg hν r Y).eq_or_lt with h0 | h0
  · have hz : ∀ X, ν X * lik r Y X = 0 := fun X =>
      (Finset.sum_eq_zero_iff_of_nonneg fun X _ => mul_nonneg (hν X) (lik_nonneg r Y X)).1
        h0.symm X (Finset.mem_univ X)
    rw [← h0, zero_mul, zero_mul, sub_zero]
    refine (Finset.sum_eq_zero fun X _ => ?_).symm
    rw [mul_right_comm, hz X, zero_mul]
  · rw [kl, Finset.mul_sum]
    have hL : ∀ L : ℝ, mass ν r Y * L = ∑ X, ν X * lik r Y X * L := fun L => by
      rw [mass, Finset.sum_mul]
    rw [hL (Real.log _), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rcases (mul_nonneg (hν X) (lik_nonneg r Y X)).eq_or_lt with h1 | h1
    · rw [post_eq, ← h1, mul_right_comm, ← h1]; simp
    · have hνX : 0 < ν X := (hν X).lt_of_ne fun h => by simp [← h] at h1
      have hl : 0 < lik r Y X := (lik_nonneg r Y X).lt_of_ne fun h => by simp [← h] at h1
      have hμX : 0 < μ X := (hμ X).lt_of_ne fun h => hνX.ne' (hs X h.symm)
      have hm : 0 < mass μ r Y :=
        (mul_pos hμX hl).trans_le (Finset.single_le_sum
          (f := fun X => μ X * lik r Y X)
          (fun X _ => mul_nonneg (hμ X) (lik_nonneg r Y X)) (Finset.mem_univ X))
      rw [post_eq, post_eq]
      have e : ν X * lik r Y X / mass ν r Y / (μ X * lik r Y X / mass μ r Y) =
          ν X / μ X / (mass ν r Y / mass μ r Y) := by field_simp
      rw [e, Real.log_div (by positivity) (by positivity)]
      field_simp

/-- **The remaining entropy is the initial entropy minus the entropy of the record.** -/
theorem Frem_eq {ν μ : (V → Bool) → ℝ} (hμ : ∀ X, 0 ≤ μ X) (hν : ∀ X, 0 ≤ ν X)
    (hs : ∀ X, μ X = 0 → ν X = 0) (t r : ℝ) :
    Frem ν μ t r = kl ν μ - ∑ S : Finset V, bern t univ S * recKL ν μ r S := by
  rw [Frem, recE_eq]
  simp only [mass_mul_kl hμ hν hs, sumOR_sub, sumOR_sum, sumOR_mul, sumOR_lik, mul_one, mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, sum_bern, one_mul]
  rfl

end CriticalMixing.HardCoreUpper
