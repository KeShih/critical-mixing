import CriticalMixing.HardCore.Upper.Moderate.Interfere

/-!
# The blue score for a fixed completion

`prelim` is the preliminary score, which uses the first free set. Its mean is bounded below by
`mean_ge`, its downward deviation by `low_tail`, and the total weight that is lost through other blue
observations by `avg_loss_le`. `blue_bound` puts the three together.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset CriticalMixing.HardCoreUpper.Rounds
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t θ : ℝ} {lam : V → ℝ} {X : V → Bool} {S E : Finset V} {Q : St V}

/-- The weight of `z` in the preliminary score. -/
def wt (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (X : V → Bool)
    (S E : Finset V) (Q : St V) (z : V) : ℝ :=
  qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) Q z * wS d t (X z)

lemma wt_nonneg (hsz : Sz G d t) (z : V) : 0 ≤ wt G ρ₀ d t lam X S E Q z :=
  mul_nonneg qual_nonneg (wS_nonneg hsz.del_pos.le (by linarith [hsz.del_le]) _)

lemma wt_le (hsz : Sz G d t) (hj : 1 ≤ jB t) (hQ : Nontop G Q) (z : V) :
    wt G ρ₀ d t lam X S E Q z ≤ 63 * d / jB t := by
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  calc _ ≤ (d : ℝ) ^ RB d t * (28 / jB t) * wS d t true :=
        mul_le_mul (qual_le hsz.two_le hsz.degree_le hj hQ z) (wS_le hsz.two_le h0 h1 _)
          (wS_nonneg h0 h1 _) (by positivity)
    _ = wS d t true * (d : ℝ) ^ RB d t * (28 / jB t) := by ring
    _ ≤ 9 / 4 * d * (28 / jB t) :=
        mul_le_mul_of_nonneg_right (wS_true_le hsz.two_le h0 h1) (by positivity)
    _ = _ := by ring

lemma sum_wt_le (hsz : Sz G d t) (hQ : Nontop G Q) :
    ∑ z, wt G ρ₀ d t lam X S E Q z ≤ 9 / 4 * d * mB t := by
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  have h2 : (0 : ℝ) ≤ del t ^ 220 := by positivity
  calc _ ≤ ∑ z, qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) Q z * wS d t true :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (wS_le hsz.two_le h0 h1 _) qual_nonneg
    _ ≤ mB t * (d : ℝ) ^ RB d t * wS d t true := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_qual_le hsz (by linarith) hQ) (wS_nonneg h0 h1 _)
    _ = mB t * (wS d t true * (d : ℝ) ^ RB d t) := by ring
    _ ≤ mB t * (9 / 4 * d) :=
        mul_le_mul_of_nonneg_left (wS_true_le hsz.two_le h0 h1) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A site that is not free has no weight. -/
lemma qual_zero {ε : ℝ} {F : Finset V} {z : V} (hz : z ∉ F) : qual G ρ₀ d t lam ε F Q z = 0 := by
  unfold qual
  rw [pavg_congr (ψ := fun _ => 0 * 0) fun p _ => ?_, pavg_mul, zero_mul]
  rw [ite_eq_right, zero_mul]
  rintro ⟨-, i, -, -, h⟩
  exact hz (mem_of_cand h)

/-- A site with positive weight is a candidate of a regular nontop query. -/
lemma exists_cand {ε : ℝ} {F : Finset V} {z : V} (hQ : Nontop G Q)
    (hz : qual G ρ₀ d t lam ε F Q z ≠ 0) :
    ∃ Q' : St V, Nontop G Q' ∧ Reg G d t lam ε F Q' ∧ z ∈ cand G d t F Q' := by
  by_contra hcon
  push Not at hcon
  refine hz ?_
  unfold qual
  rw [pavg_congr (ψ := fun _ => 0 * 0) fun p hp => ?_, pavg_mul, zero_mul]
  rw [ite_eq_right, zero_mul]
  rintro ⟨h1, i, hi, hj, h⟩
  exact hcon _ (nontop_run hQ hp i) (h1 i hi hj) h

/-! ## The mean -/

/-- The mean score of one candidate, using (8.3) and (8.4). -/
lemma score_mean (hsz : Sz G d t) {p : ℝ} (hp : |p - 1 / ((d : ℝ) + 1)| ≤ del t ^ 2 / d) :
    2 * aa d * (1 - del t) - 9 / 4 * del t ^ 2 ≤
      (wS d t false + (wS d t true - wS d t false) * p) * (d : ℝ) ^ RB d t := by
  have hd := hsz.two_le
  have hd0 : (0 : ℝ) < d := by positivity
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  obtain ⟨h2, h3⟩ := wS_diff (t := t) hd h0 h1
  have e1 := wS_mul (t := t) hd false
  have e2 := wS_mul (t := t) hd true
  simp only [Bool.false_eq_true, ite_false, ite_true, mul_one] at e1 e2
  have h4 : 1 / ((d : ℝ) + 1) - del t ^ 2 / d ≤ p := by have := (abs_le.1 hp).1; linarith
  have h5 : 0 ≤ (wS d t true - wS d t false) * (d : ℝ) ^ RB d t := mul_nonneg h2 (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h4 h5
  have e3 : wS d t false * (d : ℝ) ^ RB d t +
      (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * (1 / ((d : ℝ) + 1)) =
        2 * aa d * (1 - del t) := by
    rw [sub_mul, e1, e2, aa]; field_simp; ring
  have h7 : (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * (del t ^ 2 / d) ≤
      9 / 4 * del t ^ 2 := by
    calc _ ≤ 9 / 4 * d * (del t ^ 2 / d) := by gcongr
      _ = _ := by field_simp
  calc 2 * aa d * (1 - del t) - 9 / 4 * del t ^ 2
      ≤ wS d t false * (d : ℝ) ^ RB d t +
        (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * (1 / ((d : ℝ) + 1) - del t ^ 2 / d) := by
          rw [mul_sub]; linarith
    _ ≤ wS d t false * (d : ℝ) ^ RB d t +
        (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * p := by linarith
    _ = _ := by ring

/-- The occupation deficit of the test is small. -/
def Def (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (X : V → Bool)
    (S E : Finset V) (Q : St V) : Prop :=
  ∑ z, coef G ρ₀ d t lam (obs X S E) Q z *
    (occ (hc G (act G lam (rt t) (obs X S E))) z - if X z = true then 1 else 0) ≤ del t + del t ^ 2

/-- The lower bound for the mean of the preliminary score. -/
lemma mean_ge (hsz : Sz G d t) (hC : CandAt G d t lam ρ₀) (hQ : Nontop G Q) (hm : 0 < mB t)
    (hj : (1 - 2 * del t) * mB t ≤ ((mB t - jB t : ℕ) : ℝ))
    (hgood : 1 - del t ≤ pavg G ρ₀ d (mB t) Q fun p =>
      if Tst G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) 0 Q p then 1 else 0)
    (hdef : Def G ρ₀ d t lam X S E Q) :
    mB t * (2 * aa d - 16 * del t) ≤ ∑ z, wt G ρ₀ d t lam X S E Q z := by
  have hd := hsz.two_le
  have hd0 : (0 : ℝ) < d := by positivity
  have h0 := hsz.del_pos
  have h1 := hsz.del_le
  have hm' : (0 : ℝ) < mB t := by exact_mod_cast hm
  have hR : (0 : ℝ) < (d : ℝ) ^ RB d t := by positivity
  have ha := one_le_aa hd
  have ha' := aa_le hd
  have h220 : (0 : ℝ) ≤ del t ^ 220 := by positivity
  set Y := obs X S E with hY
  set F := Fr G lam (rt t) Y with hF
  set b := fun z => qual G ρ₀ d t lam (del t ^ 220) F Q z with hb
  set p := fun z => occ (hc G (act G lam (rt t) Y)) z with hp
  set μ := 2 * aa d * (1 - del t) - 9 / 4 * del t ^ 2 with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; nlinarith
  have hterm : ∀ z, b z * (μ / (d : ℝ) ^ RB d t) - mB t * (coef G ρ₀ d t lam Y Q z *
      (p z - if X z = true then 1 else 0)) ≤ wt G ρ₀ d t lam X S E Q z := by
    intro z
    have e : wt G ρ₀ d t lam X S E Q z = b z * (wS d t false + (wS d t true - wS d t false) * p z) -
        mB t * (coef G ρ₀ d t lam Y Q z * (p z - if X z = true then 1 else 0)) := by
      rw [wt, coef, ite_eq_left hQ]
      change b z * wS d t (X z) = _ - mB t * (b z * ((wS d t true - wS d t false) / mB t) * _)
      cases X z
      · simp only [Bool.false_eq_true, ite_false]; field_simp; ring
      · simp only [ite_true]; field_simp; ring
    rw [e]
    refine sub_le_sub_right ?_ _
    by_cases hz : b z = 0
    · rw [hz, zero_mul, zero_mul]
    · obtain ⟨Q', h2, h3, h4⟩ := exists_cand hQ hz
      refine mul_le_mul_of_nonneg_left ?_ qual_nonneg
      rw [div_le_iff₀ hR]
      refine score_mean hsz ?_
      have h5 := (hC F Q' h2 (h3.mono (Finset.Subset.refl _) (by linarith)) z h4).1
      rwa [hF, ← act_eq] at h5
  refine le_trans ?_ (Finset.sum_le_sum fun z _ => hterm z)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : (1 - 2 * del t) * mB t * (1 - del t) * μ ≤
      (∑ z, b z) * (μ / (d : ℝ) ^ RB d t) := by
    rw [hb, sum_qual hsz (by linarith) hQ]
    rw [show ∀ x y : ℝ, x * (d : ℝ) ^ RB d t * y * (μ / (d : ℝ) ^ RB d t) = x * y * μ from
      fun x y => by field_simp]
    refine mul_le_mul_of_nonneg_right ?_ hμ0
    exact mul_le_mul hj hgood (by linarith) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hdef hm'.le
  have h4 : 2 * aa d - 16 * del t + (del t + del t ^ 2) ≤ (1 - 2 * del t) * (1 - del t) * μ := by
    rw [hμ]
    have h5 : del t ^ 2 ≤ del t / 10 := by nlinarith
    have h6 : 1 - 3 * del t ≤ (1 - 2 * del t) * (1 - del t) := by nlinarith
    have h7 : (1 - 3 * del t) * μ ≤ (1 - 2 * del t) * (1 - del t) * μ :=
      mul_le_mul_of_nonneg_right h6 hμ0
    rw [hμ] at h7
    refine le_trans ?_ h7
    have h8 : 0 ≤ del t ^ 2 := sq_nonneg _
    have h9 : 0 ≤ del t ^ 3 := by positivity
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 ha'), mul_nonneg h8 (sub_nonneg.2 ha)]
  have h5 := mul_le_mul_of_nonneg_left h4 hm'.le
  linarith

/-! ## The deviation -/

/-- A linear function of the coins falls below its mean by `s` with small probability. -/
lemma low_tail {c : ℝ} (hc : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V)
      (u b s : ℝ) (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b →
      (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      ∑ B ∈ A.powerset, bern u A B *
        (if s ≤ |f B - ∑ B' ∈ A.powerset, bern u A B' * f B'| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s)))) (hc0 : 0 < c)
    (A : Finset V) (f : V → ℝ) {b u s v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 0 < s) (hb : 0 < b)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ b) (hv : u * ∑ z ∈ A, f z ≤ v) :
    avg u A (fun B => if s ≤ u * ∑ z ∈ A, f z - ∑ z ∈ B, f z then 1 else 0) ≤
      2 * Real.exp (-(c * s ^ 2 / (b * (v + s)))) := by
  have h := hc V A u b s f (fun B => ∑ z ∈ B, f z) hu0 hu1 hs hb (fun z _ => hf z) ?_
  swap
  · intro z _ B _
    have e : ∑ w ∈ insert z B, f w - ∑ w ∈ B.erase z, f w = f z := by
      have e0 : insert z B = insert z (B.erase z) := by
        ext w; by_cases hw : w = z <;> simp [hw]
      rw [e0, Finset.sum_insert (Finset.notMem_erase z B)]
      ring
    rw [e, abs_of_nonneg (hf z).1]
  have hmean : ∑ B' ∈ A.powerset, bern u A B' * ∑ z ∈ B', f z = u * ∑ z ∈ A, f z :=
    avg_linear u A f
  rw [hmean] at h
  have hsq : u * ∑ z ∈ A, f z ^ 2 ≤ b * v := by
    have : ∑ z ∈ A, f z ^ 2 ≤ b * ∑ z ∈ A, f z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (hf z).2 (hf z).1
    calc u * ∑ z ∈ A, f z ^ 2 ≤ u * (b * ∑ z ∈ A, f z) := mul_le_mul_of_nonneg_left this hu0
      _ = b * (u * ∑ z ∈ A, f z) := by ring
      _ ≤ b * v := mul_le_mul_of_nonneg_left hv hb.le
  have hsum0 : 0 ≤ u * ∑ z ∈ A, f z ^ 2 :=
    mul_nonneg hu0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (avg_mono hu0 hu1 fun B _ => ?_) (h.trans ?_)
  · split_ifs with h1 h2
    · exact le_rfl
    · refine absurd (h1.trans ?_) h2
      rw [abs_sub_comm]; exact le_abs_self _
    · exact zero_le_one
    · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc u * ∑ z ∈ A, f z ^ 2 + b * s ≤ b * v + b * s := by linarith
      _ = _ := by ring

/-! ## The loss -/

/-- The total score lost by interference, as a function of the blue set. -/
def lossB (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (X : V → Bool)
    (S E : Finset V) (Q : St V) (B : Finset V) : ℝ :=
  ∑ z ∈ B, wS d t true * lost G ρ₀ d t lam (rt t) X S E Q z (B.erase z)

lemma lossB_nonneg (hsz : Sz G d t) (B : Finset V) : 0 ≤ lossB G ρ₀ d t lam X S E Q B :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (wS_nonneg hsz.del_pos.le (by linarith [hsz.del_le]) _) (lost_nonneg _ _ _)

/-- The blue score is at least the preliminary score minus the loss. -/
lemma blue_ge (hsz : Sz G d t) (hQ : Nontop G Q) {B : Finset V} (hB : B ⊆ Sᶜ) :
    ∑ z ∈ B, wt G ρ₀ d t lam X S E Q z - lossB G ρ₀ d t lam X S E Q B ≤
      ∑ z ∈ B, score G ρ₀ d t lam Q (obs X (S ∪ B) E) z := by
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  rw [lossB, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have hzS : z ∉ S := Finset.mem_compl.1 (hB hz)
  have e1 : (S ∪ B).erase z = S ∪ B.erase z := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hzS]
  have e2 : decide (z ∈ (obs X (S ∪ B) E).O) = X z := by
    cases hX : X z <;> simp [obs, hX, hz]
  rw [score, ite_eq_left hQ, e2, ers_obs, e1, wt]
  have h2 := qual_sub_le (G := G) (ρ₀ := ρ₀) (d := d) (t := t) (lam := lam) (r := rt t) (X := X)
    (S := S) (E := E) Q z (B.erase z)
  have h3 := mul_le_mul_of_nonneg_right h2 (wS_nonneg (d := d) h0 h1 (X z))
  have h4 := mul_le_mul_of_nonneg_right (wS_le (t := t) hsz.two_le h0 h1 (X z))
    (lost_nonneg (G := G) (ρ₀ := ρ₀) (d := d) (t := t) (lam := lam) (r := rt t) (X := X) (S := S)
      (E := E) Q z (B.erase z))
  linarith

lemma avg_loss_le (hsz : Sz G d t) (hQ : Nontop G Q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    avg θ Sᶜ (lossB G ρ₀ d t lam X S E Q) ≤ θ * (9 / 4 * d * mB t * eta d t θ) := by
  have hδ0 := hsz.del_pos.le
  have hδ1 : del t ≤ 1 := by linarith [hsz.del_le]
  have hw := wS_nonneg (d := d) hδ0 hδ1 true
  have hη := eta_nonneg hsz h0
  have h220 : (0 : ℝ) ≤ del t ^ 220 := by positivity
  set L := fun z B => lost G ρ₀ d t lam (rt t) X S E Q z B with hL
  have e1 : avg θ Sᶜ (lossB G ρ₀ d t lam X S E Q) =
      avg θ Sᶜ fun B => ∑ z ∈ Sᶜ, wS d t true * if z ∈ B then L z (B.erase z) else 0 := by
    refine avg_congr fun B hB => ?_
    rw [lossB, ← Finset.sum_subset hB fun z _ hz => by rw [ite_eq_right hz, mul_zero]]
    exact Finset.sum_congr rfl fun z hz => by rw [ite_eq_left hz]
  rw [e1, avg_sum]
  calc _ ≤ ∑ z ∈ Sᶜ, wS d t true * (θ * (eta d t θ *
        qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) Q z)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [avg_mul, avg_erase hz]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (avg_lost_le hsz h0 h1 hQ z) h0) hw
    _ ≤ ∑ z, wS d t true * (θ * (eta d t θ *
        qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) Q z)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
          mul_nonneg hw (mul_nonneg h0 (mul_nonneg hη qual_nonneg))
    _ = θ * eta d t θ * wS d t true *
        ∑ z, qual G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) Q z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ θ * eta d t θ * wS d t true * (mB t * (d : ℝ) ^ RB d t) :=
        mul_le_mul_of_nonneg_left (sum_qual_le hsz (by linarith) hQ) (by positivity)
    _ = θ * eta d t θ * mB t * (wS d t true * (d : ℝ) ^ RB d t) := by ring
    _ ≤ θ * eta d t θ * mB t * (9 / 4 * d) :=
        mul_le_mul_of_nonneg_left (wS_true_le hsz.two_le hδ0 hδ1) (by positivity)
    _ = _ := by ring

/-! ## The blue bound -/

/-- **The blue bound.** The probability that the blue score is below `T₀` is at most the deviation
probability plus the Markov bound for the loss. -/
theorem blue_bound {c : ℝ} (hc : ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset V)
      (u b s : ℝ) (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b →
      (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      ∑ B ∈ A.powerset, bern u A B *
        (if s ≤ |f B - ∑ B' ∈ A.powerset, bern u A B' * f B'| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s)))) (hc0 : 0 < c)
    (hsz : Sz G d t) (hC : CandAt G d t lam ρ₀) (hQ : Nontop G Q) (hm : 0 < mB t) (hj1 : 1 ≤ jB t)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hj : (1 - 2 * del t) * mB t ≤ ((mB t - jB t : ℕ) : ℝ))
    (hgood : 1 - del t ≤ pavg G ρ₀ d (mB t) Q fun p =>
      if Tst G ρ₀ d t lam (del t ^ 220) (Fr G lam (rt t) (obs X S E)) 0 Q p then 1 else 0)
    (hdef : Def G ρ₀ d t lam X S E Q) {T₀ : ℝ}
    (hT : T₀ ≤ θ * mB t * (2 * aa d - 18 * del t)) :
    avg θ Sᶜ (fun B => if ∑ z ∈ B, score G ρ₀ d t lam Q (obs X (S ∪ B) E) z < T₀ then 1 else 0) ≤
      2 * Real.exp (-(c * (del t * θ * mB t) ^ 2 /
        (63 * d / jB t * (θ * (9 / 4 * d * mB t) + del t * θ * mB t)))) +
      9 / 4 * d * eta d t θ / del t := by
  have hd := hsz.two_le
  have hd0 : (0 : ℝ) < d := by positivity
  have hδ := hsz.del_pos
  have hm' : (0 : ℝ) < mB t := by exact_mod_cast hm
  have hj' : (0 : ℝ) < jB t := by exact_mod_cast hj1
  set s := del t * θ * mB t with hs
  have hs0 : 0 < s := by positivity
  set f := fun z => wt G ρ₀ d t lam X S E Q z with hf
  have hsumc : ∑ z ∈ Sᶜ, f z = ∑ z, f z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    have hzS : z ∈ S := by simpa using hz
    rw [hf]
    simp only [wt]
    rw [qual_zero (notMem_Fr hzS), zero_mul]
  have h1 := low_tail hc hc0 Sᶜ f (b := 63 * d / jB t) (u := θ) (s := s)
    (v := θ * (9 / 4 * d * mB t)) hθ0.le hθ1 hs0 (by positivity)
    (fun z => ⟨wt_nonneg hsz z, wt_le hsz hj1 hQ z⟩)
    (mul_le_mul_of_nonneg_left (hsumc ▸ sum_wt_le hsz hQ) hθ0.le)
  have h2 : avg θ Sᶜ (fun B => 1 / s * lossB G ρ₀ d t lam X S E Q B) ≤
      9 / 4 * d * eta d t θ / del t := by
    rw [avg_mul]
    calc _ ≤ 1 / s * (θ * (9 / 4 * d * mB t * eta d t θ)) :=
          mul_le_mul_of_nonneg_left (avg_loss_le hsz hQ hθ0.le hθ1) (by positivity)
      _ = _ := by rw [hs]; field_simp
  have hmean := mean_ge (X := X) (S := S) (E := E) hsz hC hQ hm hj hgood hdef
  refine le_trans (avg_mono hθ0.le hθ1 fun B hB => ?_) (le_of_eq_of_le (avg_add _ _ _ _)
    (add_le_add h1 h2))
  have hL0 := lossB_nonneg (ρ₀ := ρ₀) (lam := lam) (X := X) (S := S) (E := E) (Q := Q) hsz B
  have hL1 : 0 ≤ 1 / s * lossB G ρ₀ d t lam X S E Q B := by positivity
  by_cases h3 : ∑ z ∈ B, score G ρ₀ d t lam Q (obs X (S ∪ B) E) z < T₀
  · rw [ite_eq_left h3]
    by_cases h4 : s ≤ θ * ∑ z ∈ Sᶜ, f z - ∑ z ∈ B, f z
    · rw [ite_eq_left h4]; linarith
    · rw [ite_eq_right h4, zero_add, one_div, inv_mul_eq_div, le_div_iff₀ hs0, one_mul]
      by_contra h5
      push Not at h4 h5
      have h6 := blue_ge (ρ₀ := ρ₀) (lam := lam) (X := X) (E := E) hsz hQ hB
      have h7 := mul_le_mul_of_nonneg_left hmean hθ0.le
      rw [hsumc] at h4
      have e : θ * mB t * (2 * aa d - 18 * del t) = θ * (mB t * (2 * aa d - 16 * del t)) - 2 * s := by
        rw [hs]; ring
      have h8 : ∑ z ∈ B, f z - lossB G ρ₀ d t lam X S E Q B ≤
          ∑ z ∈ B, score G ρ₀ d t lam Q (obs X (S ∪ B) E) z := h6
      have h9 : θ * (mB t * (2 * aa d - 16 * del t)) ≤ θ * ∑ z, f z := h7
      linarith
  · rw [ite_eq_right h3]
    split_ifs <;> linarith

end CriticalMixing.HardCoreUpper.Moderate
