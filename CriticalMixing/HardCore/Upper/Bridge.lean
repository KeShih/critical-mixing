import CriticalMixing.HardCore.Upper.Density
import CriticalMixing.HardCore.Upper.SiteEnt
import CriticalMixing.Shared.CompareTilt

/-!
# The posterior law on the free set

Switching off the known occupied sites `O ∪ R` maps the support of the posterior injectively into the
configurations of the free set. The image of the posterior of a hard-core law is the hard-core law with
activities `act G lam r Y`, and entropy, means, covariances and update entropies do not change.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Records

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Switch off the known occupied sites. -/
def fr (Y : Rec V) (X : V → Bool) : V → Bool := fun v => X v && decide (v ∉ Y.O ∪ Y.R)

/-- The known occupied sites are occupied. -/
def Knows (Y : Rec V) (X : V → Bool) : Prop := ∀ v ∈ Y.O ∪ Y.R, X v = true

theorem fr_of_mem {Y : Rec V} {v : V} (h : v ∈ Y.O ∪ Y.R) (X : V → Bool) : fr Y X v = false := by
  simp only [fr, h, not_true_eq_false, decide_false, Bool.and_false]

theorem fr_of_notMem {Y : Rec V} {v : V} (h : v ∉ Y.O ∪ Y.R) (X : V → Bool) : fr Y X v = X v := by
  simp only [fr, h, not_false_eq_true, decide_true, Bool.and_true]

theorem fr_inj {Y : Rec V} {X Z : V → Bool} (hX : Knows Y X) (hZ : Knows Y Z)
    (h : fr Y X = fr Y Z) : X = Z := by
  funext v
  by_cases hv : v ∈ Y.O ∪ Y.R
  · rw [hX v hv, hZ v hv]
  · rw [← fr_of_notMem hv X, ← fr_of_notMem hv Z, h]

theorem fr_update {Y : Rec V} {i : V} (hi : i ∉ Y.O ∪ Y.R) (X : V → Bool) (b : Bool) :
    fr Y (Function.update X i b) = Function.update (fr Y X) i b := by
  funext v
  by_cases hv : v = i
  · subst hv; rw [fr_of_notMem hi]; simp
  · simp [fr, hv]

theorem Knows.update {Y : Rec V} {i : V} (hi : i ∉ Y.O ∪ Y.R) {X : V → Bool} (hX : Knows Y X)
    (b : Bool) : Knows Y (Function.update X i b) := fun v hv => by
  have : v ≠ i := fun e => hi (e ▸ hv)
  rw [Function.update_of_ne this]; exact hX v hv

/-- Integration against the image law. -/
theorem sum_freeLaw (Y : Rec V) (p h : (V → Bool) → ℝ) :
    ∑ τ, freeLaw Y p τ * h τ = ∑ X, p X * h (fr Y X) := by
  simp only [freeLaw, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rfl

theorem freeLaw_nonneg {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (Y : Rec V) (τ : V → Bool) :
    0 ≤ freeLaw Y p τ := Finset.sum_nonneg fun X _ => by
  split_ifs
  · exact hp X
  · exact le_rfl

theorem freeLaw_eq_zero {Y : Rec V} {p : (V → Bool) → ℝ} {τ : V → Bool}
    (h : ∀ X, fr Y X = τ → p X = 0) : freeLaw Y p τ = 0 := Finset.sum_eq_zero fun X _ => by
  split_ifs with e
  · exact h X e
  · rfl

theorem freeLaw_fr {Y : Rec V} {p : (V → Bool) → ℝ} (hp : ∀ X, p X ≠ 0 → Knows Y X)
    {Z : V → Bool} (hZ : Knows Y Z) : freeLaw Y p (fr Y Z) = p Z := by
  refine (Finset.sum_eq_single Z (fun X _ hX => ?_) fun h => absurd (Finset.mem_univ _) h).trans
    (ite_eq_left rfl)
  split_ifs with e
  · by_contra h0
    exact hX (fr_inj (hp X h0) hZ e)
  · rfl

theorem pairS_freeLaw {Y : Rec V} {p : (V → Bool) → ℝ} (hp : ∀ X, p X ≠ 0 → Knows Y X) {i : V}
    (hi : i ∉ Y.O ∪ Y.R) {Z : V → Bool} (hZ : Knows Y Z) :
    pairS (freeLaw Y p) i (fr Y Z) = pairS p i Z := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← fr_update hi, freeLaw_fr hp (hZ.update hi b)]

theorem occ_freeLaw {Y : Rec V} (p : (V → Bool) → ℝ) {i : V} (hi : i ∉ Y.O ∪ Y.R) :
    occ (freeLaw Y p) i = occ p i := by
  have h := sum_freeLaw Y p fun τ => Shared.occ τ i
  refine h.trans (Finset.sum_congr rfl fun X _ => ?_)
  simp only [Shared.occ, fr_of_notMem hi]

/-- The joint occupation probability. -/
def joint (p : (V → Bool) → ℝ) (i j : V) : ℝ := ∑ σ, if σ i = true ∧ σ j = true then p σ else 0

theorem joint_freeLaw {Y : Rec V} (p : (V → Bool) → ℝ) {i j : V} (hi : i ∉ Y.O ∪ Y.R)
    (hj : j ∉ Y.O ∪ Y.R) : joint (freeLaw Y p) i j = joint p i j := by
  have h := sum_freeLaw Y p fun τ => if τ i = true ∧ τ j = true then 1 else 0
  simpa only [joint, fr_of_notMem hi, fr_of_notMem hj, mul_ite, mul_one, mul_zero] using h

theorem post_isLaw {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) {r : ℝ} {Y : Rec V}
    (hm : 0 < mass p r Y) : IsLaw (post p r Y) where
  nonneg X := div_nonneg (mul_nonneg (hp X) (lik_nonneg r Y X)) hm.le
  sum_eq_one := by
    simp only [post_eq, ← Finset.sum_div]
    exact div_self hm.ne'

theorem post_ne_zero {p : (V → Bool) → ℝ} {r : ℝ} {Y : Rec V} {X : V → Bool}
    (h : post p r Y X ≠ 0) : p X ≠ 0 ∧ Compat Y X := by
  rw [post_eq] at h
  have h1 := left_ne_zero_of_mul (div_ne_zero_iff.1 h).1
  have h2 := right_ne_zero_of_mul (div_ne_zero_iff.1 h).1
  refine ⟨h1, ?_⟩
  by_contra hc
  exact h2 (ite_eq_right hc)

theorem _root_.CriticalMixing.HardCoreUpper.Compat.knows {Y : Rec V} {X : V → Bool} (h : Compat Y X) : Knows Y X := fun v hv => by
  rcases Finset.mem_union.1 hv with hv | hv
  · rw [← h.1] at hv; exact (Finset.mem_filter.1 hv).2
  · exact h.2 v hv

theorem compat_obs (X : V → Bool) (S E : Finset V) : Compat (obs X S E) X :=
  ⟨rfl, fun _ hv => (Finset.mem_filter.1 hv).2⟩

theorem mass_obs_pos {p : (V → Bool) → ℝ} (hp : ∀ X, 0 ≤ p X) (r : ℝ) {X : V → Bool}
    (hX : p X ≠ 0) (S E : Finset V) : 0 < mass p r (obs X S E) := by
  refine Finset.sum_pos' (fun Z _ => mul_nonneg (hp Z) (lik_nonneg r _ Z))
    ⟨X, Finset.mem_univ _, mul_pos ((hp X).lt_of_ne' hX) ?_⟩
  rw [lik, ite_eq_left (compat_obs X S E)]
  exact Real.exp_pos _

theorem hcW_ne_zero {G : SimpleGraph V} {ℓ : V → ℝ} {σ : V → Bool} :
    hcW G ℓ σ ≠ 0 ↔ Indep G σ ∧ ∀ v, σ v = true → ℓ v ≠ 0 := by
  unfold hcW
  split_ifs with h
  · rw [Finset.prod_ne_zero_iff]
    refine ⟨fun H => ⟨h, fun v hv => by simpa [hv] using H v (Finset.mem_univ v)⟩,
      fun H v _ => ?_⟩
    split_ifs with hv
    · exact H.2 v hv
    · exact one_ne_zero
  · exact ⟨fun H => absurd rfl H, fun H => absurd H.1 h⟩

theorem act_ne_zero {G : SimpleGraph V} {lam : V → ℝ} {r : ℝ} {Y : Rec V} {v : V} :
    act G lam r Y v ≠ 0 ↔
      v ∉ Y.S ∧ v ∉ Y.R ∧ (∀ u ∈ Y.O ∪ Y.R, ¬G.Adj u v) ∧ lam v ≠ 0 := by
  unfold act
  split_ifs with h
  · refine ⟨fun H => absurd rfl H, fun H => ?_⟩
    rcases h with h | h | ⟨u, hu, ha⟩
    · exact absurd h H.1
    · exact absurd h H.2.1
    · exact absurd ha (H.2.2.1 u hu)
  · push Not at h
    simp only [ne_eq, mul_eq_zero, Real.exp_ne_zero, or_false]
    exact ⟨fun H => ⟨h.1, h.2.1, h.2.2, H⟩, fun H => H.2.2.2⟩

theorem act_of_free {G : SimpleGraph V} {lam : V → ℝ} {r : ℝ} {Y : Rec V} {v : V}
    (h : act G lam r Y v ≠ 0) : act G lam r Y v = lam v * Real.exp (-r) := by
  unfold act at h ⊢
  split_ifs at h ⊢ with h1
  · exact absurd rfl h
  · rfl

section Fixed

variable {G : SimpleGraph V} {lam : V → ℝ} {r : ℝ} {X₀ : V → Bool} {S E : Finset V}

theorem notMem_known_of_free {v : V} (h : act G lam r (obs X₀ S E) v ≠ 0) :
    v ∉ (obs X₀ S E).O ∪ (obs X₀ S E).R := fun hv => by
  obtain ⟨h1, h2, _⟩ := act_ne_zero.1 h
  rcases Finset.mem_union.1 hv with hv | hv
  · exact h1 (Finset.mem_filter.1 hv).1
  · exact h2 hv

/-- Occupied sites outside the known ones are free. -/
theorem free_of_occ {X : V → Bool} (hX : hcW G lam X ≠ 0) (hc : Compat (obs X₀ S E) X) {v : V}
    (hv : X v = true) (hn : v ∉ (obs X₀ S E).O ∪ (obs X₀ S E).R) :
    act G lam r (obs X₀ S E) v ≠ 0 := by
  obtain ⟨hi, hl⟩ := hcW_ne_zero.1 hX
  rw [act_ne_zero]
  refine ⟨fun hS => hn (Finset.mem_union_left _ ?_), fun hR => hn (Finset.mem_union_right _ hR),
    fun u hu ha => hi u v ha ⟨hc.knows u hu, hv⟩, hl v hv⟩
  rw [← hc.1]; exact Finset.mem_filter.2 ⟨hS, hv⟩

/-- A fixed site has the same value in all compatible configurations. -/
theorem fixed_value {X : V → Bool} (hX₀ : hcW G lam X₀ ≠ 0) (hX : hcW G lam X ≠ 0)
    (hc : Compat (obs X₀ S E) X) {i : V} (hi : act G lam r (obs X₀ S E) i = 0) : X i = X₀ i := by
  by_cases hk : i ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R
  · rw [hc.knows i hk, (compat_obs X₀ S E).knows i hk]
  · have h1 : X i ≠ true := fun h => free_of_occ (r := r) hX hc h hk hi
    have h2 : X₀ i ≠ true := fun h => free_of_occ (r := r) hX₀ (compat_obs X₀ S E) h hk hi
    rw [Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2]

/-- The posterior weight factors through the free part. -/
theorem weight_factor {X : V → Bool} (hX : hcW G lam X ≠ 0) (hc : Compat (obs X₀ S E) X) :
    hcW G lam X * lik r (obs X₀ S E) X =
      (∏ v, if v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R then lam v * Real.exp (-r) else 1) *
        hcW G (act G lam r (obs X₀ S E)) (fr (obs X₀ S E) X) := by
  obtain ⟨hi, hl⟩ := hcW_ne_zero.1 hX
  have hfi : Indep G (fr (obs X₀ S E) X) := fun u v ha h => by
    refine hi u v ha ⟨?_, ?_⟩
    · exact (Bool.and_eq_true_iff.1 h.1).1
    · exact (Bool.and_eq_true_iff.1 h.2).1
  have e1 : Real.exp (-r * (univ.filter fun v => X v = true).card) =
      ∏ v, if X v = true then Real.exp (-r) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_natCast_mul,
      mul_comm]
  rw [lik, ite_eq_left hc, hcW, ite_eq_left hi, hcW, ite_eq_left hfi, e1, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hk : v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R
  · rw [fr_of_mem hk, ite_eq_left hk, ite_eq_left (hc.knows v hk), ite_eq_left (hc.knows v hk)]
    simp
  · rw [fr_of_notMem hk, ite_eq_right hk]
    by_cases hv : X v = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, act_of_free (free_of_occ hX hc hv hk), one_mul]
    · rw [ite_eq_right hv, ite_eq_right hv, ite_eq_right hv]

/-- Every feasible configuration of the free set comes from a compatible configuration. -/
theorem exists_lift (hX₀ : hcW G lam X₀ ≠ 0) {τ : V → Bool}
    (hτ : hcW G (act G lam r (obs X₀ S E)) τ ≠ 0) :
    ∃ Z, hcW G lam Z ≠ 0 ∧ Compat (obs X₀ S E) Z ∧ fr (obs X₀ S E) Z = τ := by
  obtain ⟨hi, hl⟩ := hcW_ne_zero.1 hτ
  obtain ⟨hi₀, hl₀⟩ := hcW_ne_zero.1 hX₀
  have hk₀ := (compat_obs X₀ S E).knows
  have hn : ∀ v, τ v = true → v ∉ (obs X₀ S E).O ∪ (obs X₀ S E).R := fun v hv =>
    notMem_known_of_free (hl v hv)
  have hZ : ∀ v, (τ v || decide (v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R)) = true ↔
      τ v = true ∨ v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R := fun v => by simp
  refine ⟨fun v => τ v || decide (v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R), ?_, ⟨?_, ?_⟩, ?_⟩
  · refine hcW_ne_zero.2 ⟨fun u v ha h => ?_, fun v hv => ?_⟩
    · rcases (hZ u).1 h.1 with h1 | h1 <;> rcases (hZ v).1 h.2 with h2 | h2
      · exact hi u v ha ⟨h1, h2⟩
      · exact (act_ne_zero.1 (hl u h1)).2.2.1 v h2 ha.symm
      · exact (act_ne_zero.1 (hl v h2)).2.2.1 u h1 ha
      · exact hi₀ u v ha ⟨hk₀ u h1, hk₀ v h2⟩
    · rcases (hZ v).1 hv with h1 | h1
      · exact (act_ne_zero.1 (hl v h1)).2.2.2
      · exact hl₀ v (hk₀ v h1)
  · ext v
    rw [Finset.mem_filter, hZ]
    refine ⟨fun h => ?_, fun h => ⟨(Finset.mem_filter.1 h).1, Or.inr (Finset.mem_union_left _ h)⟩⟩
    rcases h.2 with h1 | h1
    · exact absurd h.1 (act_ne_zero.1 (hl v h1)).1
    · exact Finset.mem_filter.2 ⟨h.1, hk₀ v h1⟩
  · exact fun v hv => (hZ v).2 (Or.inr (Finset.mem_union_right _ hv))
  · funext v
    by_cases hk : v ∈ (obs X₀ S E).O ∪ (obs X₀ S E).R
    · rw [fr_of_mem hk]
      exact (Bool.eq_false_iff.2 fun h => hn v h hk).symm
    · rw [fr_of_notMem hk]; simp only [hk, decide_false, Bool.or_false]

end Fixed

theorem eq_gibbs {w f : (V → Bool) → ℝ} {K : ℝ} (h : ∀ τ, f τ = K * w τ) (h1 : ∑ τ, f τ = 1) :
    f = gibbs w := by
  simp only [h, ← Finset.mul_sum] at h1
  have hZ : ∑ τ, w τ ≠ 0 := right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  funext τ
  rw [h, gibbs, eq_div_iff hZ, mul_right_comm, h1, one_mul]

theorem sum_freeLaw_one (Y : Rec V) (p : (V → Bool) → ℝ) : ∑ τ, freeLaw Y p τ = ∑ X, p X := by
  simpa using sum_freeLaw Y p fun _ => 1

theorem act_nonneg {G : SimpleGraph V} {lam : V → ℝ} (h : ∀ v, 0 ≤ lam v) (r : ℝ) (Y : Rec V)
    (v : V) : 0 ≤ act G lam r Y v := by
  unfold act; split_ifs
  · exact le_rfl
  · exact mul_nonneg (h v) (Real.exp_pos _).le

/-- **The posterior bridge.** -/
theorem _root_.CriticalMixing.HardCoreUpper.posteriorBridge : PosteriorBridge := by
  intro V _ _ G d lam ν r hS hν _ X₀ S E hX₀
  have hlam := hS.nonneg
  have hμ0 := (hc_isLaw G hlam).nonneg
  have hμs : ∀ X, hc G lam X = 0 → ν X = 0 := fun X h => hν.supp X ((hc_eq_zero G hlam X).1 h)
  have hW₀ : hcW G lam X₀ ≠ 0 := fun h => hX₀ (hν.supp X₀ h)
  have hμX₀ : hc G lam X₀ ≠ 0 := fun h => hW₀ ((hc_eq_zero G hlam X₀).1 h)
  intro Y ℓ π ξ
  have hℓ : ∀ v, 0 ≤ ℓ v := act_nonneg hlam r Y
  have hmμ : 0 < mass (hc G lam) r Y := mass_obs_pos hμ0 r hμX₀ S E
  have hmν : 0 < mass ν r Y := mass_obs_pos hν.nonneg r hX₀ S E
  have hπ : IsLaw π := post_isLaw hμ0 hmμ
  have hξ : IsLaw ξ := post_isLaw hν.nonneg hmν
  have gπ : ∀ X, π X ≠ 0 → hcW G lam X ≠ 0 ∧ Compat Y X := fun X h =>
    ⟨fun e => (post_ne_zero h).1 ((hc_eq_zero G hlam X).2 e), (post_ne_zero h).2⟩
  have gξ : ∀ X, ξ X ≠ 0 → hcW G lam X ≠ 0 ∧ Compat Y X := fun X h =>
    ⟨fun e => (post_ne_zero h).1 (hν.supp X e), (post_ne_zero h).2⟩
  have hac : ∀ X, π X = 0 → ξ X = 0 := fun X h => by
    by_contra h0
    obtain ⟨h1, h2⟩ := gξ X h0
    have : 0 < π X := div_pos (mul_pos ((hμ0 X).lt_of_ne' fun e => h1 ((hc_eq_zero G hlam X).1 e))
      (by rw [lik, ite_eq_left h2]; exact Real.exp_pos _)) hmμ
    exact this.ne' h
  have kπ : ∀ X, π X ≠ 0 → Knows Y X := fun X h => (gπ X h).2.knows
  have kξ : ∀ X, ξ X ≠ 0 → Knows Y X := fun X h => (gξ X h).2.knows
  set c₀ := ∏ v, if v ∈ Y.O ∪ Y.R then lam v * Real.exp (-r) else 1
  have hne : ∀ X, hcW G lam X ≠ 0 → Compat Y X → hcW G ℓ (fr Y X) ≠ 0 := fun X h1 h2 h0 => by
    have := weight_factor (r := r) h1 h2
    rw [h0, mul_zero, lik, ite_eq_left h2] at this
    exact mul_ne_zero h1 (Real.exp_ne_zero _) this
  -- the image of the reference posterior
  have e1 : freeLaw Y π = hc G ℓ := by
    refine eq_gibbs (K := c₀ / (∑ σ, hcW G lam σ) / mass (hc G lam) r Y) (fun τ => ?_)
      ((sum_freeLaw_one Y π).trans hπ.sum_eq_one)
    by_cases hτ : hcW G ℓ τ = 0
    · rw [hτ, mul_zero]
      refine freeLaw_eq_zero fun X hX => ?_
      by_contra h0
      exact hne X (gπ X h0).1 (gπ X h0).2 (hX ▸ hτ)
    · obtain ⟨Z, hZ1, hZ2, rfl⟩ := exists_lift hW₀ hτ
      rw [freeLaw_fr kπ hZ2.knows]
      have h := weight_factor (r := r) hZ1 hZ2
      change hcW G lam Z / (∑ σ, hcW G lam σ) * lik r Y Z / mass (hc G lam) r Y = _
      rw [div_mul_eq_mul_div, h]
      ring
  have hfξ0 : ∀ τ, 0 ≤ freeLaw Y ξ τ := freeLaw_nonneg hξ.nonneg Y
  have e2 : SubLaw (hcW G ℓ) (freeLaw Y ξ) :=
    ⟨⟨hfξ0, (sum_freeLaw_one Y ξ).trans hξ.sum_eq_one⟩, fun τ hτ => freeLaw_eq_zero fun X hX => by
      by_contra h0
      exact hne X (gξ X h0).1 (gξ X h0).2 (hX ▸ hτ)⟩
  have hfac : ∀ τ, hc G ℓ τ = 0 → freeLaw Y ξ τ = 0 := fun τ h =>
    e2.supp τ ((hc_eq_zero G hℓ τ).1 h)
  have e3 : kl (freeLaw Y ξ) (hc G ℓ) = kl ξ π := by
    refine (sum_freeLaw Y ξ fun τ => Real.log (freeLaw Y ξ τ / hc G ℓ τ)).trans
      (Finset.sum_congr rfl fun X _ => ?_)
    by_cases h0 : ξ X = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [← e1, freeLaw_fr kξ (kξ X h0), freeLaw_fr kπ (kξ X h0)]
  have e4 : ∀ i, ℓ i ≠ 0 → i ∉ Y.O ∪ Y.R := fun i hi => notMem_known_of_free hi
  -- sites that are not free
  have hfix : ∀ p : (V → Bool) → ℝ, (∀ X, p X ≠ 0 → hcW G lam X ≠ 0 ∧ Compat Y X) →
      ∀ i, ℓ i = 0 → ∀ X, p X ≠ 0 → X i = X₀ i := fun p hp i hi X h0 =>
    fixed_value hW₀ (hp X h0).1 (hp X h0).2 hi
  have hfo : ∀ p : (V → Bool) → ℝ, IsLaw p → (∀ X, p X ≠ 0 → hcW G lam X ≠ 0 ∧ Compat Y X) →
      ∀ i, ℓ i = 0 → occ p i = if X₀ i = true then 1 else 0 := by
    intro p hp hg i hi
    have : ∀ X, (if X i = true then p X else 0) = if X₀ i = true then p X else 0 := fun X => by
      by_cases h0 : p X = 0
      · rw [h0]; simp
      · rw [hfix p hg i hi X h0]
    rw [occ_eq_sum]
    simp only [this]
    split_ifs
    · exact hp.sum_eq_one
    · exact Finset.sum_const_zero
  have hz : ∀ i, ℓ i = 0 → ∀ σ : V → Bool, σ i = true → hc G ℓ σ = 0 := fun i hi σ hσ => by
    rw [hc_eq_zero G hℓ]
    by_contra h0
    exact (hcW_ne_zero.1 h0).2 i hσ hi
  have hcovz : ∀ i, ℓ i = 0 → ∀ j, cov π i j = cov (hc G ℓ) i j := by
    intro i hi j
    have a1 : ∀ σ, (if σ i = true ∧ σ j = true then hc G ℓ σ else 0) = 0 := fun σ => by
      split_ifs with h
      · exact hz i hi σ h.1
      · rfl
    have a2 : ∀ σ, (if σ i = true then hc G ℓ σ else 0) = 0 := fun σ => by
      split_ifs with h
      · exact hz i hi σ h
      · rfl
    have a3 : ∀ X, (if X i = true ∧ X j = true then π X else 0) =
        (if X₀ i = true then 1 else 0) * if X j = true then π X else 0 := fun X => by
      by_cases h0 : π X = 0
      · rw [h0]; simp
      · rw [hfix π gπ i hi X h0]
        by_cases h1 : X₀ i = true <;> simp [h1]
    rw [cov_eq_sum, cov_eq_sum, hfo π hπ gπ i hi, occ_eq_sum (hc G ℓ) i]
    simp only [a1, a2, a3, Finset.sum_const_zero, zero_mul, sub_zero, ← Finset.mul_sum]
    rw [← occ_eq_sum, sub_self]
  refine ⟨e1, e2, e3, fun i hi => ⟨?_, (occ_freeLaw ξ (e4 i hi)).symm⟩, fun i hi => ?_, ?_, ?_⟩
  · rw [← e1, occ_freeLaw π (e4 i hi)]
  · rw [hfo π hπ gπ i hi, hfo ξ hξ gξ i hi]
  · intro i j
    by_cases hi : ℓ i = 0
    · exact hcovz i hi j
    by_cases hj : ℓ j = 0
    · rw [cov, cov, Shared.covar_comm, Shared.covar_comm (hc G ℓ)]; exact hcovz j hj i
    · rw [cov_eq_sum, cov_eq_sum, ← e1, occ_freeLaw π (e4 i hi), occ_freeLaw π (e4 j hj)]
      congr 1
      exact (joint_freeLaw π (e4 i hi) (e4 j hj)).symm
  · refine Finset.sum_le_sum fun i _ => ?_
    have hWn := hcW_nonneg G hℓ
    by_cases hi : ℓ i = 0
    · -- the update at a fixed site does nothing on the free side
      refine le_trans (le_of_eq ?_) (siteEnt_nonneg hπ.nonneg hξ.nonneg hac i)
      rw [siteEnt_eq hWn hfξ0 e2.supp]
      refine Finset.sum_eq_zero fun τ _ => ?_
      by_cases h0 : freeLaw Y ξ τ = 0
      · rw [h0, zero_mul]
      have hτ : τ i = false := by
        have h1 : hcW G ℓ τ ≠ 0 := fun h => h0 (e2.supp τ h)
        exact Bool.eq_false_iff.2 fun h => (hcW_ne_zero.1 h1).2 i h hi
      have hu : Function.update τ i false = τ := by rw [← hτ, Function.update_eq_self]
      have ht : hcW G ℓ (Function.update τ i true) = 0 := by
        by_contra h1
        exact (hcW_ne_zero.1 h1).2 i (by simp) hi
      have p1 : pairS (freeLaw Y ξ) i τ = freeLaw Y ξ τ := by
        rw [pairS, Fintype.sum_bool, hu, e2.supp _ ht, zero_add]
      have p2 : pairS (hcW G ℓ) i τ = hcW G ℓ τ := by
        rw [pairS, Fintype.sum_bool, hu, ht, zero_add]
      rw [p1, p2, sub_self, mul_zero]
    · refine le_of_eq ?_
      rw [← siteEnt_gibbs hWn hfξ0 e2.supp (sum_hcW_pos G hℓ)]
      change siteEnt (hc G ℓ) _ i = _
      rw [siteEnt_eq (hc_isLaw G hℓ).nonneg hfξ0 hfac, siteEnt_eq hπ.nonneg hξ.nonneg hac]
      refine (sum_freeLaw Y ξ fun τ => Real.log (freeLaw Y ξ τ / hc G ℓ τ) -
        Real.log (pairS (freeLaw Y ξ) i τ / pairS (hc G ℓ) i τ)).trans
          (Finset.sum_congr rfl fun X _ => ?_)
      by_cases h0 : ξ X = 0
      · rw [h0, zero_mul, zero_mul]
      · have hk := kξ X h0
        rw [← e1, freeLaw_fr kξ hk, freeLaw_fr kπ hk, pairS_freeLaw kξ (e4 i hi) hk,
          pairS_freeLaw kπ (e4 i hi) hk]

end CriticalMixing.HardCoreUpper.Records
