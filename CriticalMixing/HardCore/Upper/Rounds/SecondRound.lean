import CriticalMixing.HardCore.Upper.Rounds.Exchange
import CriticalMixing.HardCore.Upper.Rounds.Reveal
import CriticalMixing.HardCore.Upper.Rounds.Operator
import CriticalMixing.HardCore.Upper.Rounds.Facts

/-!
# The mean discrepancy after a second round (Lemma 7.2)

`one_reveal`: revealing one more site `j` changes the mean discrepancy at `i` by
`-Cov(X_i, X_j) / v_j * z_j`. With the weights of `reveal_weights` the difference between the first
discrepancy and the mean of the second is an average of such terms, and the split of `z` at each
intermediate record gives the two vectors.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

section OneSite

variable {p q : (V → Bool) → ℝ}

/-- The probability that `i` and `j` are both occupied. -/
def occ2 (p : (V → Bool) → ℝ) (i j : V) : ℝ := ∑ σ, if σ i = true ∧ σ j = true then p σ else 0

theorem occ2_le (hp : IsLaw p) (i j : V) : 0 ≤ occ2 p i j ∧ occ2 p i j ≤ occ p j := by
  rw [occ_eq_sum, occ2]
  constructor
  · exact Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hp.nonneg σ; exact le_rfl]
  · refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = true <;> simp [h1, h2, hp.nonneg σ]

theorem occ2_ge (hp : IsLaw p) (i j : V) : occ p i - occ2 p i j ≤ 1 - occ p j ∧
    0 ≤ occ p i - occ2 p i j := by
  have e : occ p i - occ2 p i j = ∑ σ, if σ i = true ∧ σ j = false then p σ else 0 := by
    rw [occ_eq_sum, occ2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h1 : σ i <;> cases h2 : σ j <;> simp
  have e2 : 1 - occ p j = ∑ σ, if σ j = false then p σ else 0 := by
    rw [occ_eq_sum, ← hp.sum_eq_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h2 : σ j <;> simp
  rw [e, e2]
  constructor
  · refine Finset.sum_le_sum fun σ _ => ?_
    by_cases h1 : σ i = true <;> by_cases h2 : σ j = false <;> simp [h1, h2, hp.nonneg σ]
  · exact Finset.sum_nonneg fun σ _ => by split_ifs <;> [exact hp.nonneg σ; exact le_rfl]

/-- The mean of a function of one spin. -/
theorem sum_spin (hp : IsLaw p) (j : V) (m : Bool → ℝ) :
    ∑ σ, p σ * m (σ j) = occ p j * m true + (1 - occ p j) * m false := by
  have e2 : 1 - occ p j = ∑ σ, if σ j = false then p σ else 0 := by
    rw [occ_eq_sum, ← hp.sum_eq_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases h2 : σ j <;> simp
  rw [e2, occ_eq_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases h2 : σ j <;> simp

/-- The algebra of one observation. The prediction of `X_i` given `X_j` under `q` is affine, and the
law `p` puts no mass on a value of `X_j` that `q` excludes. -/
theorem one_site_algebra {a b x y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx : 0 ≤ x ∧ x ≤ b)
    (hax : 0 ≤ a - x ∧ a - x ≤ 1 - b) (h0 : b = 0 → y = 0) (h1 : b = 1 → y = 1) :
    y * (x / b) + (1 - y) * ((a - x) / (1 - b)) - a = (x - a * b) / (b * (1 - b)) * (y - b) := by
  rcases hb0.eq_or_lt with h | h
  · have hx0 : x = 0 := le_antisymm (h ▸ hx.2) hx.1
    rw [h0 h.symm, ← h, hx0]; simp
  rcases hb1.eq_or_lt with h' | h'
  · have hx0 : a - x = 0 := le_antisymm (by rw [h'] at hax; simpa using hax.2) hax.1
    rw [h1 h', h']; simp; linarith
  · have h2 : 1 - b ≠ 0 := by linarith
    field_simp
    ring

end OneSite

variable {ν μ : (V → Bool) → ℝ} {r θ : ℝ} {Y : Rec V}

/-- The probability of `X_i = 1` after revealing the site `j`. -/
theorem occ_post_single (hμ : ∀ X, 0 ≤ μ X) (hY : Good μ Y) {X : V → Bool} (hX : Compat Y X)
    (i j : V) : occ (post μ r (Y.add X {j})) i =
      if X j = true then occ2 (post μ r Y) i j / occ (post μ r Y) j
        else (occ (post μ r Y) i - occ2 (post μ r Y) i j) / (1 - occ (post μ r Y) j) := by
  set q := post μ r Y with hq
  have hqL : IsLaw q := post_isLaw hμ hY
  have hagr : ∀ Z, agr {j} X Z ↔ Z j = X j := fun Z => by simp [agr]
  rw [occ_eq_sum]
  simp only [post_add hμ hY hX, ← hq, hagr]
  have e : ∀ Z : V → Bool, (if Z i = true then
      (if Z j = X j then q Z else 0) / ∑ Z', (if Z' j = X j then q Z' else 0) else 0) =
      (if Z i = true ∧ Z j = X j then q Z else 0) / ∑ Z', (if Z' j = X j then q Z' else 0) := by
    intro Z
    by_cases h1 : Z i = true <;> by_cases h2 : Z j = X j <;> simp [h1, h2]
  simp only [e, ← Finset.sum_div]
  cases h : X j with
  | true => rw [ite_eq_left rfl, occ_eq_sum q j, occ2]
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    congr 1
    · rw [occ_eq_sum, occ2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases h1 : σ i <;> cases h2 : σ j <;> simp
    · rw [occ_eq_sum, ← hqL.sum_eq_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases h2 : σ j <;> simp

/-- The response `T i j = Cov(X_i, X_j) / v_j` of the reference law at a record. -/
def resp (μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (i j : V) : ℝ :=
  cov (post μ r Y) i j / var1 (post μ r Y) j

/-- **One more site.** -/
theorem one_reveal (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y)
    (i j : V) : ∑ X, post ν r Y X * disc ν μ r (Y.add X {j}) i =
      disc ν μ r Y i - resp μ r Y i j * disc ν μ r Y j := by
  have hYμ := good_mono hs hY
  set p := post ν r Y with hp
  set q := post μ r Y with hq
  have hpL : IsLaw p := post_isLaw hν.nonneg hY
  have hqL : IsLaw q := post_isLaw hμ.nonneg hYμ
  have hsp : ∀ X, q X = 0 → p X = 0 := post_supp hμ.nonneg hs hYμ
  -- the input law keeps its mean
  have h1 : ∑ X, p X * occ (post ν r (Y.add X {j})) i = occ p i := by
    have := post_tower (r := r) hν.nonneg hY {j} fun _ X' => if X' i = true then 1 else 0
    rw [occ_eq_sum p i]
    refine Eq.trans ?_ (this.trans ?_)
    · refine Finset.sum_congr rfl fun X _ => ?_
      rw [occ_eq_sum]
      change post ν r Y X * _ = _
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
    · simp [hp]
  -- the reference prediction is a function of the new value
  have h2 : ∑ X, p X * occ (post μ r (Y.add X {j})) i =
      occ p j * (occ2 q i j / occ q j) +
        (1 - occ p j) * ((occ q i - occ2 q i j) / (1 - occ q j)) := by
    have := sum_spin hpL j fun b => if b = true then occ2 q i j / occ q j
      else (occ q i - occ2 q i j) / (1 - occ q j)
    simp only [ite_true, Bool.false_eq_true, ite_false] at this
    rw [← this]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases h0 : p X = 0
    · simp [h0]
    · rw [occ_post_single hμ.nonneg hYμ (post_ne_zero h0).2]
  have e : ∑ X, p X * disc ν μ r (Y.add X {j}) i =
      ∑ X, p X * occ (post ν r (Y.add X {j})) i - ∑ X, p X * occ (post μ r (Y.add X {j})) i := by
    simp only [disc, mul_sub, Finset.sum_sub_distrib]
  have hz0 : occ q j = 0 → occ p j = 0 := by
    intro h
    rw [occ_eq_sum] at h ⊢
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => by
      split_ifs <;> [exact hqL.nonneg σ; exact le_rfl]).1 h
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have h4 := h3 σ hσ
    split_ifs with h5
    · rw [ite_eq_left h5] at h4; exact hsp σ h4
    · rfl
  have hz1 : occ q j = 1 → occ p j = 1 := by
    intro h
    have key : ∀ {f : (V → Bool) → ℝ}, IsLaw f →
        1 - occ f j = ∑ σ, if σ j = false then f σ else 0 := by
      intro f hf
      rw [occ_eq_sum, ← hf.sum_eq_one, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases h2 : σ j <;> simp
    have h3 := key hqL
    rw [h, sub_self] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => by
      split_ifs <;> [exact hqL.nonneg σ; exact le_rfl]).1 h3.symm
    have h5 : 1 - occ p j = 0 := by
      rw [key hpL]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have h6 := h4 σ hσ
      split_ifs with h7
      · rw [ite_eq_left h7] at h6; exact hsp σ h6
      · rfl
    linarith
  have halg := one_site_algebra (occ_mem hqL j).1 (occ_mem hqL j).2 (occ2_le hqL i j)
    ⟨(occ2_ge hqL i j).2, (occ2_ge hqL i j).1⟩ hz0 hz1
  have hcov : cov q i j = occ2 q i j - occ q i * occ q j := cov_eq_sum q i j
  rw [e, h1, h2]
  unfold resp disc
  rw [← hp, ← hq, hcov, var1]
  linarith

theorem add_empty (Y : Rec V) (X : V → Bool) : Y.add X ∅ = Y := by
  refine Rec.ext ?_ ?_ rfl
  · exact Finset.union_empty _
  · change Y.O ∪ (∅ : Finset V).filter _ = Y.O
    rw [Finset.filter_empty, Finset.union_empty]

theorem add_insert (Y : Rec V) (X : V → Bool) (j : V) (B : Finset V) :
    Y.add X (insert j B) = (Y.add X B).add X {j} := by
  have e : insert j B = B ∪ {j} := by rw [Finset.union_comm]; rfl
  refine Rec.ext ?_ ?_ rfl
  · change Y.S ∪ insert j B = Y.S ∪ B ∪ {j}
    rw [e, Finset.union_assoc]
  · change Y.O ∪ (insert j B).filter _ = Y.O ∪ B.filter _ ∪ ({j} : Finset V).filter _
    rw [e, Finset.filter_union, Finset.union_assoc]

/-- The mean discrepancy after revealing `insert j B` against the one after revealing `B`. -/
theorem reveal_step (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0) (hY : Good ν Y)
    (i j : V) (B : Finset V) :
    ∑ X, post ν r Y X * disc ν μ r (Y.add X B) i -
        ∑ X, post ν r Y X * disc ν μ r (Y.add X (insert j B)) i =
      ∑ X, post ν r Y X * (resp μ r (Y.add X B) i j * disc ν μ r (Y.add X B) j) := by
  have h := post_tower_rec (r := r) hν.nonneg hY B
    (fun Y' X' => disc ν μ r (Y'.add X' {j}) i)
    (fun Y' => disc ν μ r Y' i - resp μ r Y' i j * disc ν μ r Y' j)
    fun X hX => one_reveal hμ hν hs (good_of_post hX B) i j
  simp only [add_insert]
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun X _ => by ring

/-- The mean of `T x` over the second round, with the interpolation weights. -/
def respMean (ν μ : (V → Bool) → ℝ) (r : ℝ) (Y : Rec V) (κ : Finset V → ℝ)
    (x : Rec V → V → ℝ) (i : V) : ℝ :=
  ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ X, post ν r Y X *
    ∑ j ∈ (Y.S)ᶜ \ B, resp μ r (Y.add X B) i j * x (Y.add X B) j

theorem respMean_add (κ : Finset V → ℝ) (x y : Rec V → V → ℝ) (i : V) :
    respMean ν μ r Y κ (fun Y' j => x Y' j + y Y' j) i =
      respMean ν μ r Y κ x i + respMean ν μ r Y κ y i := by
  simp only [respMean, mul_add, Finset.sum_add_distrib]

/-- **The difference between the first discrepancy and the mean of the second.** -/
theorem disc_sub_fresh (hμ : IsLaw μ) (hν : IsLaw ν) (hs : ∀ X, μ X = 0 → ν X = 0)
    (hY : Good ν Y) {κ : Finset V → ℝ}
    (hκ : ∀ φ : Finset V → ℝ, φ ∅ - avg θ (Y.S)ᶜ φ =
      ∑ B ∈ (Y.S)ᶜ.powerset, κ B * ∑ j ∈ (Y.S)ᶜ \ B, (φ B - φ (insert j B))) (i : V) :
    disc ν μ r Y i - fresh ν r θ Y (fun X B => disc ν μ r (Y.add X B) i) =
      respMean ν μ r Y κ (disc ν μ r) i := by
  have h := hκ fun B => ∑ X, post ν r Y X * disc ν μ r (Y.add X B) i
  simp only [add_empty, ← Finset.sum_mul, (post_isLaw (r := r) hν.nonneg hY).sum_eq_one,
    one_mul] at h
  rw [fresh_swap, h]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [reveal_step hμ hν hs hY, Finset.mul_sum]
  rw [Finset.sum_comm]

end CriticalMixing.HardCoreUpper.Rounds
