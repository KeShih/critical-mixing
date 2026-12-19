import CriticalMixing.HardCore.Upper.Curve
import CriticalMixing.Shared.CompareField

/-!
# The sharp bound (3.5)

Section 10. For one record, the free sites split into four classes: exceptional rows, sites with
`q > B p`, sites with a relative change above `δ²`, and the rest. On the rest the restricted field
comparison applies with the constant `R = (1 + C δ) / t` of Proposition 6.1, since the fields are at most
`C δ² t ≤ r / 2`. The other classes cost `o(δ) F / t`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

/-! ### Scalars -/

/-- `δ` is small for small `t`. -/
theorem del_small {η : ℝ} (hη : 0 < η) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.exp (-1 / η)) :
    del t ≤ η := by
  have h2 : Real.log t ≤ -1 / η := (Real.log_le_iff_le_exp h0).2 h1
  have h3 : 1 / η ≤ 1 - Real.log t := by
    have : -1 / η = -(1 / η) := by ring
    linarith
  have h4 : 1 ≤ 1 - Real.log t := by
    have : 0 < 1 / η := by positivity
    have : -1 / η = -(1 / η) := by ring
    linarith
  have h5 : 1 / η ≤ (1 - Real.log t) ^ 2 := by nlinarith
  rw [del]
  calc ((1 - Real.log t) ^ 2)⁻¹ ≤ (1 / η)⁻¹ := inv_anti₀ (by positivity) h5
    _ = η := by rw [one_div, inv_inv]

/-- The constant in `sqrt_mul_del_pow`. -/
def Pw (k : ℕ) : ℝ := (4 * ((k : ℝ) + 1)) ^ (2 * (k + 1))

theorem Pw_pos (k : ℕ) : 0 < Pw k := by unfold Pw; positivity

/-- Every power of `δ⁻¹` is negligible against `t^{-1/2}`. -/
theorem sqrt_mul_del_pow (k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    √t * (del t)⁻¹ ^ k ≤ Pw k * del t := by
  set y := -Real.log t with hy
  have hy0 : 0 ≤ y := by linarith [Real.log_nonpos h0.le h1]
  have hL : 1 - Real.log t = 1 + y := by rw [hy]; ring
  set m : ℝ := 4 * ((k : ℝ) + 1) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h2 : 1 + y ≤ m * Real.exp (y / m) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y / m)) hm0.le
    have : m * (y / m + 1) = y + m := by field_simp
    linarith
  have h3 : (1 + y) ^ (2 * (k + 1)) ≤ Pw k * Real.exp (y / 2) := by
    calc (1 + y) ^ (2 * (k + 1)) ≤ (m * Real.exp (y / m)) ^ (2 * (k + 1)) :=
          pow_le_pow_left₀ (by linarith) h2 _
      _ = Pw k * Real.exp (y / 2) := by
          rw [mul_pow, ← Real.exp_natCast_mul, Pw]
          congr 2
          rw [hm]; push_cast; field_simp; ring
  have h4 : √t = Real.exp (-(y / 2)) := by
    have : -(y / 2) = Real.log t / 2 := by rw [hy]; ring
    rw [this, Real.exp_half, Real.exp_log h0]
  have hd : del t = ((1 + y) ^ 2)⁻¹ := by rw [del, hL]
  have hp : 0 < (1 + y) ^ 2 := by positivity
  rw [hd, inv_inv, ← div_eq_mul_inv, le_div_iff₀ hp, mul_assoc, ← pow_succ, ← pow_mul, h4]
  calc Real.exp (-(y / 2)) * (1 + y) ^ (2 * (k + 1))
      ≤ Real.exp (-(y / 2)) * (Pw k * Real.exp (y / 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Pw k * (Real.exp (-(y / 2)) * Real.exp (y / 2)) := by ring
    _ = Pw k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem abs_log_le {a : ℝ} (h : |a - 1| ≤ 1 / 2) : |Real.log a| ≤ 2 * |a - 1| := by
  have ha := (abs_le.1 h).1
  have h0 : 0 < a := by linarith
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at h2
  have h3 : a⁻¹ - 1 ≤ 2 * |a - 1| := by
    have e : a⁻¹ - 1 = (1 - a) / a := by field_simp
    rw [e, div_le_iff₀ h0]
    have h4 : 1 - a ≤ |a - 1| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith [abs_nonneg (a - 1)]
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (a - 1), abs_nonneg (a - 1)]

theorem berKL_self (q : ℝ) : berKL q q = 0 := by
  have h : ∀ x : ℝ, x * Real.log (x / x) = 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx, zero_mul]
    · rw [div_self hx, Real.log_one, mul_zero]
  simp only [berKL, Shared.bernKL, h, add_zero]

theorem berKL_nonneg {q p : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (p0 : 0 ≤ p) (p1 : p < 1)
    (h : p = 0 → q = 0) : 0 ≤ berKL q p := by
  have h1 := sub_le_mul_log_div q0 p0 h
  have h2 := sub_le_mul_log_div (sub_nonneg.2 q1) (sub_pos.2 p1).le
    fun e => absurd e (sub_pos.2 p1).ne'
  simp only [berKL, Shared.bernKL]
  linarith

/-- The chi-square bound. -/
theorem berKL_le_sq {q p : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p < 1) :
    berKL q p ≤ (q - p) ^ 2 / (p * (1 - p)) := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 < y → x * Real.log (x / y) ≤ x * (x / y - 1) := fun x y hx hy => by
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hy)) hx
  have hp' : 0 < 1 - p := sub_pos.2 p1
  have e : q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) = (q - p) ^ 2 / (p * (1 - p)) := by
    field_simp
    ring
  rw [← e]
  simp only [berKL, Shared.bernKL]
  exact add_le_add (key q p q0 p0) (key (1 - q) (1 - p) (sub_nonneg.2 q1) hp')

/-- The fields of the comparison are small when the relative change is small. -/
theorem ratio_log_le {q p u ε c : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) (hpc : c ≤ 1 - p)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : |q - p| ≤ ε * p) (hε : ε ≤ 1 / 2) (hεc : ε / c ≤ 1 / 2) :
    |Real.log ((1 - u + u * (q / p)) / (1 - u + u * ((1 - q) / (1 - p))))| ≤
      2 * ε + 2 * (ε / c) := by
  have hp' : 0 < 1 - p := hc.trans_le hpc
  have hε0 : 0 ≤ ε := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hp
    linarith [abs_nonneg (q - p)]
  have ea : 1 - u + u * (q / p) - 1 = u * ((q - p) / p) := by field_simp; ring
  have eb : 1 - u + u * ((1 - q) / (1 - p)) - 1 = u * (-(q - p) / (1 - p)) := by field_simp; ring
  have ha : |1 - u + u * (q / p) - 1| ≤ ε := by
    rw [ea, abs_mul, abs_of_nonneg hu0, abs_div, abs_of_pos hp]
    calc u * (|q - p| / p) ≤ 1 * ε :=
          mul_le_mul hu1 ((div_le_iff₀ hp).2 hz) (by positivity) zero_le_one
      _ = ε := one_mul ε
  have hb : |1 - u + u * ((1 - q) / (1 - p)) - 1| ≤ ε / c := by
    rw [eb, abs_mul, abs_of_nonneg hu0, abs_div, abs_neg, abs_of_pos hp']
    have h1 : |q - p| / (1 - p) ≤ ε / c := by
      refine div_le_div₀ hε0 (hz.trans ?_) hc hpc
      exact mul_le_of_le_one_right hε0 hp1
    calc u * (|q - p| / (1 - p)) ≤ 1 * (ε / c) :=
          mul_le_mul hu1 h1 (by positivity) zero_le_one
      _ = ε / c := one_mul _
  have hpos : ∀ a : ℝ, |a - 1| ≤ 1 / 2 → a ≠ 0 := fun a h h0 => by
    rw [h0] at h; norm_num at h
  rw [Real.log_div (hpos _ (ha.trans hε)) (hpos _ (hb.trans hεc))]
  calc |Real.log (1 - u + u * (q / p)) - Real.log (1 - u + u * ((1 - q) / (1 - p)))|
      ≤ |Real.log (1 - u + u * (q / p))| + |Real.log (1 - u + u * ((1 - q) / (1 - p)))| :=
        by rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ ≤ 2 * ε + 2 * (ε / c) := add_le_add
        ((abs_log_le (ha.trans hε)).trans (by linarith))
        ((abs_log_le (hb.trans hεc)).trans (by linarith))

theorem sum_union_le_add {ι : Type*} [DecidableEq ι] (s s' : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ s', f i ≤ ∑ i ∈ s, f i + ∑ i ∈ s', f i := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ s ∩ s') => hf i]

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Systems and orders -/

theorem sys_mono {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {b b' : ℝ} (h : Sys G d ℓ b)
    (hb : b ≤ b') : Sys G d ℓ b' := by
  refine ⟨h.two_le, h.degree_le, h.nonneg, fun v => (h.le v).trans ?_⟩
  have : (2 : ℝ) ≤ d := by exact_mod_cast h.two_le
  exact mul_le_mul_of_nonneg_right hb
    (div_nonneg (by positivity) (pow_nonneg (by linarith) _))

theorem sys_act {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} (h : Sys G d lam 1) (r : ℝ) (Y : Rec V) :
    Sys G d (act G lam r Y) (Real.exp (-r)) := by
  refine ⟨h.two_le, h.degree_le, act_nonneg h.nonneg r Y, fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (h.le v) (Real.exp_pos (-r)).le
  have h2 : 0 ≤ lam v * Real.exp (-r) := mul_nonneg (h.nonneg v) (Real.exp_pos _).le
  unfold act
  split_ifs <;> linarith

theorem isOrd_detOrd (ρ₀ : V → Ord V) : IsOrd (detOrd ρ₀) := fun v =>
  ⟨fun ρ => by unfold detOrd; split_ifs <;> norm_num, by simp [detOrd]⟩

theorem isOrd_unifOrd : IsOrd (unifOrd : V → Ord V → ℝ) := fun v => by
  have : Nonempty (Ord V) := ⟨Fintype.equivFin V⟩
  have h : (Fintype.card (Ord V) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun ρ => by unfold unifOrd; positivity, ?_⟩
  simp only [unifOrd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem exists_ordOK (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) (t : ℝ) :
    ∃ Ω : V → Ord V → ℝ, OrdOK d t Ω ∧ IsOrd Ω := by
  rcases le_or_gt (d : ℝ) ((del t)⁻¹ ^ 2) with h | h
  · exact ⟨_, Or.inl ⟨h, fun _ => Fintype.equivFin V, rfl⟩, isOrd_detOrd _⟩
  · exact ⟨_, Or.inr ⟨h, rfl⟩, isOrd_unifOrd⟩

theorem marg_ac {π ξ : (V → Bool) → ℝ} (hπ : IsLaw π) (h : ∀ σ, π σ = 0 → ξ σ = 0) (i : V)
    (h0 : occ π i = 0) : occ ξ i = 0 := by
  rw [occ_eq_sum] at h0 ⊢
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => by
    split_ifs
    · exact hπ.nonneg σ
    · exact le_rfl).1 h0
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have := hz σ hσ
  split_ifs at this ⊢
  · exact h σ this
  · rfl

/-! ### One record -/

set_option maxHeartbeats 1000000 in
/-- The free sites outside the exceptional rows, for one conditional law. -/
theorem good_rows {C₁ c C₂ B t : ℝ} {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ}
    {ξ : (V → Bool) → ℝ} {Ω : V → Ord V → ℝ} (hc0 : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hδ : del t ≤ c / (4 * (c + 1)))
    (hS : Sys G d ℓ (Real.exp (-rt t))) (hξ : SubLaw (hcW G ℓ) ξ) (hΩ : IsOrd Ω)
    (hinf : InfluenceBound)
    (hbd : ∀ v, c * ℓ v ≤ occ (hc G ℓ) v ∧ c ≤ 1 - occ (hc G ℓ) v)
    (hrow : ∀ i, ℓ i ≠ 0 → ¬BadRow G d Ω t ℓ i → ∀ h : V → ℝ, (∀ v, |h v| ≤ rt t / 2) →
      ∀ k, Phi G Ω (fld ℓ h) k (∅, i) ≤ (1 + C₁ * del t) / t)
    (hbig : ∑ i with B * occ (hc G ℓ) i < occ ξ i, (berKL (occ ξ i) (occ (hc G ℓ) i) +
      |occ ξ i - occ (hc G ℓ) i|) ≤ C₂ * kl ξ (hc G ℓ))
    (hmed : ∑ i with occ ξ i ≤ B * occ (hc G ℓ) i ∧
      del t ^ 2 * occ (hc G ℓ) i < |occ ξ i - occ (hc G ℓ) i|,
        (occ ξ i - occ (hc G ℓ) i) ^ 2 / occ (hc G ℓ) i ≤ C₂ / (del t ^ 2) ^ 2 * kl ξ (hc G ℓ)) :
    ∑ i with ℓ i ≠ 0 ∧ ¬BadRow G d Ω t ℓ i, berKL (occ ξ i) (occ (hc G ℓ) i) ≤
      ((C₂ + C₂ / c) * (del t)⁻¹ ^ 4 + (1 + C₁ * del t) / t) * kl ξ (hc G ℓ) := by
  set δ := del t
  have hδ0 : 0 < δ := del_pos ht0 ht1
  have hδ1 : δ ≤ 1 := del_le_one ht0.le ht1
  have hπ := hc_isLaw G hS.nonneg
  have hac : ∀ σ, hc G ℓ σ = 0 → ξ σ = 0 := fun σ h =>
    hξ.supp σ ((hc_eq_zero G hS.nonneg σ).1 h)
  set p := occ (hc G ℓ)
  set q := occ ξ
  set D := kl ξ (hc G ℓ)
  have hD : 0 ≤ D := Shared.kl_nonneg_of_ac hξ.toIsLaw hπ hac
  have q0 : ∀ i, 0 ≤ q i := fun i => Shared.marg_nonneg hξ.toIsLaw i
  have q1 : ∀ i, q i ≤ 1 := fun i => Shared.marg_le_one hξ.toIsLaw i
  have p0 : ∀ i, 0 ≤ p i := fun i => Shared.marg_nonneg hπ i
  have p1 : ∀ i, p i < 1 := fun i => by linarith [(hbd i).2]
  have hpq : ∀ i, p i = 0 → q i = 0 := fun i => marg_ac hπ hac i
  have hK : ∀ i, 0 ≤ berKL (q i) (p i) := fun i =>
    berKL_nonneg (q0 i) (q1 i) (p0 i) (p1 i) (hpq i)
  set A₁ := univ.filter fun i => B * p i < q i
  set A₂ := univ.filter fun i => q i ≤ B * p i ∧ δ ^ 2 * p i < |q i - p i|
  set I := univ.filter fun i => (ℓ i ≠ 0 ∧ ¬BadRow G d Ω t ℓ i) ∧ |q i - p i| ≤ δ ^ 2 * p i
  have hsub : (univ.filter fun i => ℓ i ≠ 0 ∧ ¬BadRow G d Ω t ℓ i) ⊆ A₁ ∪ (A₂ ∪ I) := by
    intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    by_cases h1 : B * p i < q i
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
    · refine Finset.mem_union_right _ ?_
      by_cases h2 : |q i - p i| ≤ δ ^ 2 * p i
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, h2⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_lt.1 h1, not_le.1 h2⟩)
  -- sites with a large increase
  have b1 : ∑ i ∈ A₁, berKL (q i) (p i) ≤ C₂ * D :=
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (abs_nonneg _)).trans hbig
  -- sites with a moderate relative change
  have b2 : ∑ i ∈ A₂, berKL (q i) (p i) ≤ C₂ / c * δ⁻¹ ^ 4 * D := by
    have h1 : ∑ i ∈ A₂, berKL (q i) (p i) ≤ ∑ i ∈ A₂, 1 / c * ((q i - p i) ^ 2 / p i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi := (Finset.mem_filter.1 hi).2
      have hp : 0 < p i := (p0 i).lt_of_ne' fun h => by
        have := hi.2; rw [h, hpq i h] at this; simp at this
      refine (berKL_le_sq (q0 i) (q1 i) hp (p1 i)).trans ?_
      rw [← div_div, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) hc0 (hbd i).2
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hmed (by positivity)).trans (le_of_eq ?_)
    rw [← pow_mul]; field_simp; ring
  -- the remaining sites: restricted field comparison
  set R := (1 + C₁ * δ) / t
  have hR : 0 < R := by positivity
  have hR1 : 1 / t ≤ R := by
    refine div_le_div_of_nonneg_right ?_ ht0.le
    linarith [mul_pos hC₁ hδ0]
  have hIp : ∀ i ∈ I, 0 < p i ∧ p i < 1 := fun i hi => by
    have hi := (Finset.mem_filter.1 hi).2
    exact ⟨(mul_pos hc0 ((hS.nonneg i).lt_of_ne' hi.1.1)).trans_le (hbd i).1, p1 i⟩
  have hδ4 : δ ≤ 1 / 4 := hδ.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hcδ : δ / c ≤ 1 / 4 := by
    rw [div_le_iff₀ hc0]
    refine hδ.trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfield : ∀ u, 0 ≤ u → u < 1 → ∀ v, |Shared.ratioField I R p q u v| ≤ rt t / 2 := by
    intro u hu0 hu1 v
    have hrt : 0 ≤ rt t / 2 := by linarith [rt_nonneg ht0.le]
    unfold Shared.ratioField
    split_ifs with hv
    · have hv' := (Finset.mem_filter.1 hv).2
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have e2 : δ ^ 2 / c ≤ δ / c := div_le_div_of_nonneg_right hδ2 hc0.le
      have h := ratio_log_le (hIp v hv).1 (hIp v hv).2.le hc0 (hbd v).2 hu0 hu1.le hv'.2
        (by linarith) (by linarith)
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
      have h3 : δ ^ 2 / c = δ * (δ / c) := by ring
      have h4 : 2 * δ ^ 2 + 2 * (δ ^ 2 / c) ≤ δ / 2 := by
        have h5 : δ + δ / c ≤ 1 / 4 := by
          have : δ + δ / c = δ * ((c + 1) / c) := by field_simp
          rw [this]
          calc δ * ((c + 1) / c) ≤ c / (4 * (c + 1)) * ((c + 1) / c) :=
                mul_le_mul_of_nonneg_right hδ (by positivity)
            _ = 1 / 4 := by field_simp
        rw [h3]; nlinarith
      refine (h.trans h4).trans ?_
      calc δ / 2 = rt t / 2 * (1 / t) := by
            have e : rt t = t * δ := rfl
            rw [e]; field_simp
        _ ≤ rt t / 2 * R := mul_le_mul_of_nonneg_left hR1 hrt
    · rw [abs_zero]; exact hrt
  have b3 : ∑ i ∈ I, berKL (q i) (p i) ≤ R * D := by
    have h := Shared.fieldComparison V (hc G ℓ) ξ hπ hξ.toIsLaw hac I R 1 hR one_pos le_rfl hIp
      fun u hu0 hu1 i hi => by
        have hi' := (Finset.mem_filter.1 hi).2.1
        set h := Shared.ratioField I R p q u
        have hh := hfield u hu0 hu1
        have hℓh : ∀ v, 0 ≤ fld ℓ h v := fun v => mul_nonneg (hS.nonneg v) (Real.exp_pos _).le
        have hne : fld ℓ h i ≠ 0 := mul_ne_zero hi'.1 (Real.exp_ne_zero _)
        change ∑ j ∈ I, |cov (Shared.tilt (hc G ℓ) h) i j| ≤ R * cov (Shared.tilt (hc G ℓ) h) i i
        rw [tilt_hc G hS.nonneg, cov_self]
        have hlaw := hc_isLaw G hℓh
        have hv : 0 ≤ var1 (hc G (fld ℓ h)) i :=
          mul_nonneg (Shared.marg_nonneg hlaw i) (sub_nonneg.2 (Shared.marg_le_one hlaw i))
        calc ∑ j ∈ I, |cov (hc G (fld ℓ h)) i j| ≤ ∑ j, |cov (hc G (fld ℓ h)) i j| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => abs_nonneg _
          _ ≤ var1 (hc G (fld ℓ h)) i * Phi G Ω (fld ℓ h) (Fintype.card V) (∅, i) :=
              hinf V G (fld ℓ h) Ω hℓh hΩ i hne
          _ ≤ var1 (hc G (fld ℓ h)) i * R :=
              mul_le_mul_of_nonneg_left (hrow i hi'.1 hi'.2 h hh _) hv
          _ = R * var1 (hc G (fld ℓ h)) i := mul_comm _ _
    rw [one_mul] at h
    exact h
  have hδi : 1 ≤ δ⁻¹ ^ 4 := one_le_pow₀ ((one_le_inv₀ hδ0).2 hδ1)
  calc _ ≤ ∑ i ∈ A₁ ∪ (A₂ ∪ I), berKL (q i) (p i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hK i
    _ ≤ ∑ i ∈ A₁, berKL (q i) (p i) + (∑ i ∈ A₂, berKL (q i) (p i) + ∑ i ∈ I, berKL (q i) (p i)) :=
        (sum_union_le_add _ _ hK).trans (add_le_add le_rfl (sum_union_le_add _ _ hK))
    _ ≤ C₂ * D + (C₂ / c * δ⁻¹ ^ 4 * D + R * D) := add_le_add b1 (add_le_add b2 b3)
    _ ≤ C₂ * δ⁻¹ ^ 4 * D + (C₂ / c * δ⁻¹ ^ 4 * D + R * D) := by
        have : C₂ * D ≤ C₂ * δ⁻¹ ^ 4 * D :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂.le hδi) hD
        linarith
    _ = _ := by ring

/-! ### Averaging -/

theorem recE_add (ν : (V → Bool) → ℝ) (t r : ℝ) (f g : Rec V → ℝ) :
    recE ν t r (fun Y => f Y + g Y) = recE ν t r f + recE ν t r g := by
  simp only [recE, mul_add, Finset.sum_add_distrib]

theorem recE_mul (ν : (V → Bool) → ℝ) (t r c : ℝ) (f : Rec V → ℝ) :
    recE ν t r (fun Y => c * f Y) = c * recE ν t r f := by
  simp only [recE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The sharp bound (3.5)** from Propositions 6.1 and 7.4, Lemma 5.1 and the influence bound. -/
theorem _root_.CriticalMixing.HardCoreUpper.sharpDecay_of (h6 : LeadingConstant) (h7 : BadRowCost) (h5 : MarginalEntropy)
    (hinf : InfluenceBound) (hbd : MarginalBounds) : SharpDecay := by
  obtain ⟨C₀, T₀, hC₀, hT₀, hT₀4, h0⟩ := entropyCurve
  obtain ⟨C₁, T₁, hC₁, hT₁, h6⟩ := h6
  obtain ⟨C₃, T₃, A, hC₃, hT₃, h7⟩ := h7
  obtain ⟨B, C₂, _, hC₂, h5⟩ := h5
  obtain ⟨c, _, hc0, _, hbd⟩ := hbd
  set K := C₂ + C₂ / c
  have hK : 0 < K := by positivity
  set C := C₁ + K * Pw 4 + C₃ * Pw A
  have hC : 0 < C := by have := Pw_pos 4; have := Pw_pos A; positivity
  set η := c / (4 * (c + 1))
  have hη : 0 < η := by positivity
  refine ⟨C₀ + C + C₀ * C, min (min T₀ T₁) (min T₃ (Real.exp (-1 / η))), by positivity,
    lt_min (lt_min hT₀ hT₁) (lt_min hT₃ (Real.exp_pos _)), ?_⟩
  intro V _ _ G d lam ν hS hν t D ht0 htT hD
  have t0 : t ≤ T₀ := htT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t1 : t ≤ T₁ := htT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : t ≤ T₃ := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : t ≤ Real.exp (-1 / η) := htT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := by linarith
  have hδη := del_small hη ht0 t4
  have hδ0 := del_pos ht0 ht1
  have hδ1 := del_le_one ht0.le ht1
  have hr0 := rt_nonneg ht0.le
  obtain ⟨_, _, hFnn, hder⟩ := h0 V G d lam ν hS hν
  obtain ⟨D', hD', _, hle⟩ := hder t ht0 t0
  rw [hD.unique hD']
  have hF : 0 ≤ FF G lam ν t := hFnn t ht0.le t0
  obtain ⟨Ω, hΩ, hΩ'⟩ := exists_ordOK V d t
  have hbad := h7 V G d lam ν Ω t ht0 t3 hS hν hΩ
  set κ := K * (del t)⁻¹ ^ 4 + (1 + C₁ * del t) / t
  have hrec : recE ν t (rt t) (fun Y =>
      ∑ i, berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i)) ≤
      recE ν t (rt t) (fun Y =>
        ∑ i with act G lam (rt t) Y i ≠ 0 ∧ BadRow G d Ω t (act G lam (rt t) Y) i,
          berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i)) +
        κ * FF G lam ν t := by
    rw [FF, Frem, ← recE_mul, ← recE_add]
    refine recE_mono hν.nonneg ht0.le ht1 hr0 fun X S E hX => ?_
    obtain ⟨_, b2, b3, b4, b5, _⟩ := posteriorBridge V G d lam ν (rt t) hS hν hr0 X S E hX
    set Y := obs X S E
    set ℓ := act G lam (rt t) Y
    have hSℓ : Sys G d ℓ (Real.exp (-rt t)) := sys_act hS (rt t) Y
    have hSℓ1 : Sys G d ℓ 1 := sys_mono hSℓ (Real.exp_le_one_iff.2 (neg_nonpos.2 hr0))
    have hSℓe : Sys G d ℓ (Real.exp 1) := sys_mono hSℓ1 (Real.one_le_exp zero_le_one)
    obtain ⟨m1, m2, _⟩ := h5 V G d ℓ (freeLaw Y (post ν (rt t) Y)) hSℓ1 b2
    have hg := good_rows hc0 hC₁ hC₂ ht0 ht1 hδη hSℓ b2 hΩ' hinf
      (fun v => ⟨(hbd V G d ℓ hSℓe v).1, (hbd V G d ℓ hSℓe v).2.2.2.2⟩)
      (fun i h1 h2 => h6 V G d ℓ Ω t ht0 t1 hSℓ hΩ' i h1 h2) m1
      (m2 (del t ^ 2) (by positivity) (pow_le_one₀ hδ0.le hδ1))
    rw [b3] at hg
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl hg)
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun i => ℓ i ≠ 0 ∧ BadRow G d Ω t ℓ i)]
    congr 1
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
    · have hi := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => hi.2 h.2⟩
    · have h1 := (Finset.mem_sdiff.1 hi)
      have hz : ℓ i = 0 := by
        by_contra hne
        refine h1.2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne, fun hb => ?_⟩)
        exact (Finset.mem_filter.1 h1.1).2 ⟨hne, hb⟩
      rw [b5 i hz, berKL_self]
    · have hi := (Finset.mem_filter.1 hi).2
      rw [(b4 i hi.1).1, (b4 i hi.1).2]
  -- the final comparison of constants
  set F := FF G lam ν t
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hts : t ≤ √t := by nlinarith [Real.sqrt_le_one.2 ht1]
  have g1 : t * (K * (del t)⁻¹ ^ 4) ≤ K * Pw 4 * del t := by
    calc t * (K * (del t)⁻¹ ^ 4) ≤ √t * (K * (del t)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_right hts (by positivity)
      _ = K * (√t * (del t)⁻¹ ^ 4) := by ring
      _ ≤ K * (Pw 4 * del t) := mul_le_mul_of_nonneg_left (sqrt_mul_del_pow 4 ht0 ht1) hK.le
      _ = _ := by ring
  have g2 : t * (C₃ * (del t)⁻¹ ^ A / √t) ≤ C₃ * Pw A * del t := by
    calc t * (C₃ * (del t)⁻¹ ^ A / √t) = √t * √t * (C₃ * (del t)⁻¹ ^ A / √t) := by rw [hss]
      _ = C₃ * (√t * (del t)⁻¹ ^ A) := by field_simp
      _ ≤ C₃ * (Pw A * del t) := mul_le_mul_of_nonneg_left (sqrt_mul_del_pow A ht0 ht1) hC₃.le
      _ = _ := by ring
  have g3 : C₃ * (del t)⁻¹ ^ A / √t + κ ≤ (1 + C * del t) / t := by
    rw [le_div_iff₀ ht0]
    have : (1 + C₁ * del t) / t * t = 1 + C₁ * del t := by field_simp
    simp only [κ, C]
    nlinarith
  have g4 : (1 + C₀ * del t) * (1 + C * del t) ≤ 1 + (C₀ + C + C₀ * C) * del t := by
    have : C₀ * C * (del t * del t) ≤ C₀ * C * del t :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hδ0.le hδ1) (by positivity)
    nlinarith
  calc -D' ≤ (1 + C₀ * del t) * recE ν t (rt t) (fun Y =>
        ∑ i, berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i)) := hle
    _ ≤ (1 + C₀ * del t) * ((1 + C * del t) / t * F) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (hrec.trans (add_le_add hbad le_rfl)).trans ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right g3 hF
    _ = (1 + C₀ * del t) * (1 + C * del t) / t * F := by ring
    _ ≤ (1 + (C₀ + C + C₀ * C) * del t) / t * F :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g4 ht0.le) hF

end CriticalMixing.HardCoreUpper.Records
