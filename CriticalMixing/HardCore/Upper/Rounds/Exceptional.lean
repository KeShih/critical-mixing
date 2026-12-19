import CriticalMixing.HardCore.Upper.Rounds.BadRow

/-!
# Proposition 7.4: the estimate at one record and the average over records
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Rounds

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two indicators of equivalent propositions, whatever their decidability instances. -/
theorem ite_iff {p q : Prop} (i : Decidable p) (j : Decidable q) (h : p ↔ q) :
    @ite ℝ p i 1 0 = @ite ℝ q j 1 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun k => hp (h.2 k)]

theorem recE_nonneg {ν : (V → Bool) → ℝ} {t r : ℝ} (hν : ∀ X, 0 ≤ ν X) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hr : 0 ≤ r) {f : Rec V → ℝ} (h : ∀ Y, Good ν Y → 0 ≤ f Y) : 0 ≤ recE ν t r f := by
  have h2 := recE_mono hν h0 h1 hr (f := fun Y => 0 * f Y) (g := f) fun Y hY => by
    rw [zero_mul]; exact h Y hY
  rwa [recE_mul, zero_mul] at h2

theorem isOrd_of_ordOK {d : ℕ} {t : ℝ} {Ω : V → Ord V → ℝ} (h : OrdOK d t Ω) : IsOrd Ω := by
  rcases h with ⟨-, ρ₀, rfl⟩ | ⟨-, rfl⟩
  · exact isOrd_detOrd ρ₀
  · intro v
    refine ⟨fun ρ => by unfold unifOrd; positivity, ?_⟩
    have : Nonempty (Ord V) := ⟨Fintype.equivFin V⟩
    have h1 : (Fintype.card (Ord V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [unifOrd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

section OneRecord

variable {G : SimpleGraph V} {d : ℕ} {lam : V → ℝ} {ν : (V → Bool) → ℝ} {r L CL B C c₁ : ℝ}

theorem bw_le (hS : Sys G d lam 1) (hν : IsLaw ν) (hμs : ∀ X, hc G lam X = 0 → ν X = 0)
    (hr : 0 ≤ r) (hL : 2 < L) {Y : Rec V} (hY : Good ν Y) (hR : RecData G d lam ν r L CL Y)
    {Cl : ℝ} (hCl : 0 < Cl) (hlamC : lamC d ≤ Cl / d) (i : V) :
    bw G lam ν r L Y i ≤ L ^ 2 * Cl / d := by
  unfold bw
  split_ifs with h
  · obtain ⟨hl, hz⟩ := disc_le hS hν hr hL hY hR hμs h.1 h.2
    have h1 : disc ν (hc G lam) r Y i ^ 2 ≤ (L * lam i) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have h2 : lam i ≤ Cl / d := by
      have := hS.le i; rw [one_mul] at this; exact this.trans hlamC
    calc disc ν (hc G lam) r Y i ^ 2 / lam i ≤ (L * lam i) ^ 2 / lam i :=
          div_le_div_of_nonneg_right h1 hl.le
      _ = L ^ 2 * lam i := by field_simp
      _ ≤ L ^ 2 * (Cl / d) := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
      _ = _ := by ring
  · positivity

/-- The query is exceptional at `Y`, and the failure event does not occur. -/
def thinEv (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (lam : V → ℝ)
    (Vf : St V → Rec V → Finset V → Prop) (Q : St V) (Y Y' : Rec V) (B' : Finset V) : Prop :=
  EQ G d Ω t (act G lam (rt t) Y) Q ∧ ¬Vf Q Y' B'

/-- The terms that are not charged to the divergence of the record. -/
def rest (G : SimpleGraph V) (d : ℕ) (Ω : V → Ord V → ℝ) (t : ℝ) (lam : V → ℝ)
    (ν : (V → Bool) → ℝ) (B : ℝ) (Vf : St V → Rec V → Finset V → Prop) (i : V) (Q : St V)
    (Y : Rec V) : ℝ :=
  fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y fun X B' =>
    small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i *
      if thinEv G d Ω t lam Vf Q Y (Y.add X B') B' then 1 else 0

/-- **The estimate at one record.** -/
theorem record_bound {Ω : V → Ord V → ℝ} {t : ℝ} (hΩ : IsOrd Ω) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d lam 1) (hν : IsLaw ν) (hμs : ∀ X, hc G lam X = 0 → ν X = 0) (hL : 2 < L)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hF : ∀ Y, Good ν Y → PostFacts G lam ν (rt t) B C c₁ Y)
    {Y : Rec V} (hY : Good ν Y) (hR : RecData G d lam ν (rt t) L CL Y) {P CS CO : ℝ}
    (hP0 : 0 ≤ P) (hP : ∀ i, ∑ Q, pw G d Ω t i Q ≤ P)
    (hSR : ∃ u v : V → ℝ, (∀ i, disc ν (hc G lam) (rt t) Y i -
        fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y (fun X B' => disc ν (hc G lam) (rt t) (Y.add X B') i) =
          u i + v i) ∧
      ∑ i, u i ^ 2 / lam i ≤ CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 *
        kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y) ∧
      ∑ i, |v i| ≤ CS * t ^ (3 / 2 : ℝ) / rt t * kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y))
    (Vf : St V → Rec V → Finset V → Prop)
    (hcost : ∑ i, bw G lam ν (rt t) L Y i * prefSum G d Ω t (fun Q =>
      if EQ G d Ω t (act G lam (rt t) Y) Q ∧ Nontop G Q ∧ √t < fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y
        (fun X B' => if Vf Q (Y.add X B') B' then 1 else 0) then 1 else 0) i ≤
          CO * kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y)) :
    ∑ i with act G lam (rt t) Y i ≠ 0 ∧ BadRow G d Ω t (act G lam (rt t) Y) i,
        berKL (occ (post ν (rt t) Y) i) (occ (post (hc G lam) (rt t) Y) i) ≤
      (CL + 3 / c₁ * (del t)⁻¹ ^ 24 * (CO + P *
        (2 * L * (CS * t ^ (3 / 2 : ℝ) / rt t + C) +
          3 * (CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 + √t * (C / rt t))))) *
        kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y) +
      ∑ i, ∑ Q, 3 * (3 / c₁) * (del t)⁻¹ ^ 24 * pw G d Ω t i Q * rest G d Ω t lam ν B Vf i Q Y := by
  have hr := rt_pos h0 h1
  have hr1 := rt_le_one h0 h1
  have hθ0 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg h0.le _
  have hθ1 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le h1 (by norm_num)
  have hd := del_pos h0 h1
  obtain ⟨u, v, huv, hu, hv⟩ := hSR
  set θ := t ^ (3 / 2 : ℝ) with hθ
  set D := kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y) with hD
  have hbig0 : ∀ i, 0 ≤ fresh ν (rt t) θ Y
      (fun X B' => |big B ν (hc G lam) (rt t) (Y.add X B') i|) := fun i =>
    fresh_nonneg hν.nonneg hθ0 hθ1 hY fun _ _ _ _ => abs_nonneg _
  have hsm0 : ∀ i, 0 ≤ fresh ν (rt t) θ Y
      (fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i) := fun i =>
    fresh_nonneg hν.nonneg hθ0 hθ1 hY fun _ _ _ _ => div_nonneg (sq_nonneg _) (hS.nonneg i)
  have hrest0 : ∀ i Q, 0 ≤ rest G d Ω t lam ν B Vf i Q Y := fun i Q =>
    fresh_nonneg hν.nonneg hθ0 hθ1 hY fun _ _ _ _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (hS.nonneg i)) (by split_ifs <;> norm_num)
  set H : V → ℝ := fun i => 2 * L * (|v i| + fresh ν (rt t) θ Y
      (fun X B' => |big B ν (hc G lam) (rt t) (Y.add X B') i|)) +
    3 * (u i ^ 2 / lam i + √t * fresh ν (rt t) θ Y
      (fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i)) with hH
  have hH0 : ∀ i, 0 ≤ H i := fun i => by
    have h2 := hbig0 i
    have h3 := hsm0 i
    have h4 : 0 ≤ u i ^ 2 / lam i := div_nonneg (sq_nonneg _) (hS.nonneg i)
    rw [hH]; positivity
  have hsplit := row_split (G := G) (d := d) (t := t) hΩ hP
    (fun Q => EQ G d Ω t (act G lam (rt t) Y) Q)
    (fun Q => EQ G d Ω t (act G lam (rt t) Y) Q ∧ Nontop G Q ∧ √t < fresh ν (rt t) θ Y
      (fun X B' => if Vf Q (Y.add X B') B' then 1 else 0))
    (bw G lam ν (rt t) L Y) H (fun i Q => 3 * rest G d Ω t lam ν B Vf i Q Y)
    (bw_nonneg hS.nonneg ν (rt t) L Y) hH0 (fun i Q => mul_nonneg (by norm_num) (hrest0 i Q))
    (fun i Q hQ hE hC' => by
      have hτ : fresh ν (rt t) θ Y (fun X B' => if Vf Q (Y.add X B') B' then 1 else 0) ≤ √t :=
        not_lt.1 fun h => hC' ⟨hE, hQ, h⟩
      by_cases hi : act G lam (rt t) Y i ≠ 0 ∧
          occ (post ν (rt t) Y) i ≤ L * occ (post (hc G lam) (rt t) Y) i
      swap
      · rw [bw, ite_eq_right hi]
        exact add_nonneg (hH0 i) (mul_nonneg (by norm_num) (hrest0 i Q))
      obtain ⟨hl, hz⟩ := disc_le hS hν hr.le hL hY hR hμs hi.1 hi.2
      rw [bw, ite_eq_left hi]
      refine (core_split hν hθ0 hθ1 hY hl (by linarith)
        (fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i)
        (fun X B' => big B ν (hc G lam) (rt t) (Y.add X B') i)
        (fun X B' => Vf Q (Y.add X B') B') (u := u i) (v := v i) ?_ hz hτ).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)))
      · have h2 := huv i
        simp only [← disc_split]
        linarith
      · unfold rest
        congr 1
        funext X B'
        congr 1
        exact if_congr ⟨fun h => ⟨hE, h⟩, fun h => h.2⟩ rfl rfl)
  have hHsum : ∑ i, H i ≤ (2 * L * (CS * θ / rt t + C) +
      3 * (CS * θ ^ 2 / rt t ^ 3 + √t * (C / rt t))) * D := by
    have e1 := fresh_big_le hS hν hμs hC hθ0 hθ1 hF hY
    have e2 := fresh_small_le hS hν hμs hr hC hθ0 hθ1 hF hY
    have e3 : ∑ i, H i = 2 * L * (∑ i, |v i| + ∑ i, fresh ν (rt t) θ Y
        (fun X B' => |big B ν (hc G lam) (rt t) (Y.add X B') i|)) +
        3 * (∑ i, u i ^ 2 / lam i + √t * ∑ i, fresh ν (rt t) θ Y
          (fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i)) := by
      rw [hH]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e3]
    have k1 := mul_le_mul_of_nonneg_left (add_le_add hv e1) (by linarith : 0 ≤ 2 * L)
    have k2 := add_le_add hu (mul_le_mul_of_nonneg_left e2 (Real.sqrt_nonneg t))
    refine (add_le_add k1 (mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 3))).trans
      (le_of_eq ?_)
    ring
  have hbad := bad_le (Ω := Ω) (t := t) hΩ h0 h1 hS hν hr hr1 hc₁ hY hμs hR (hF Y hY)
  refine hbad.trans ?_
  have hKa : 0 ≤ 3 / c₁ * (del t)⁻¹ ^ 24 := by positivity
  have k1 := hsplit.trans (add_le_add (add_le_add (b := CO * D)
    (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
      congr 2
      funext Q
      exact ite_iff _ _ Iff.rfl)) hcost)
    (mul_le_mul_of_nonneg_left hHsum hP0)) le_rfl)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left k1 hKa)).trans (le_of_eq ?_)
  have e4 : ∑ i, ∑ Q, 3 * (3 / c₁) * (del t)⁻¹ ^ 24 * pw G d Ω t i Q *
      rest G d Ω t lam ν B Vf i Q Y = 3 / c₁ * (del t)⁻¹ ^ 24 *
        ∑ i, ∑ Q, pw G d Ω t i Q * (3 * rest G d Ω t lam ν B Vf i Q Y) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e4]
  ring

/-- The terms not charged to one record, after averaging. This is where the order of conditioning
changes. -/
theorem rest_le {Ω : V → Ord V → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hS : Sys G d lam 1)
    (hν : IsLaw ν) (Vf : St V → Rec V → Finset V → Prop) (i : V) (Q : St V)
    (hthin : ∀ X (W E : Finset V), ν X ≠ 0 → ∑ B' ∈ W.powerset, bern (betaB t) W B' *
      (if EQ G d Ω t (act G lam (rt t) (obs X (W \ B') E)) Q ∧ ¬Vf Q (obs X W E) B' then 1 else 0) ≤
        Real.exp (-t ^ (-1 / 4 : ℝ))) :
    recE ν t (rt t) (rest G d Ω t lam ν B Vf i Q) ≤ Real.exp (-t ^ (-1 / 4 : ℝ)) *
      recE ν t (rt t) fun Y => fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y
        fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i := by
  refine thin_le hν.nonneg h0 h1 (Real.rpow_nonneg h0.le _)
    (Real.rpow_le_one h0.le h1 (by norm_num)) (rt_pos h0 h1).le (thinEv G d Ω t lam Vf Q)
    (fun Y' => small B ν (hc G lam) (rt t) Y' i ^ 2 / lam i)
    (fun Y' _ => div_nonneg (sq_nonneg _) (hS.nonneg i)) fun X W E hX => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun B' _ => ?_)) (hthin X W E hX)
  exact congrArg (bern (betaB t) W B' * ·) (if_congr Iff.rfl rfl rfl)

/-- **The average over the record.** -/
theorem average_bound {Ω : V → Ord V → ℝ} {t : ℝ} (hΩ : IsOrd Ω) (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d lam 1) (hν : IsLaw ν) (hμs : ∀ X, hc G lam X = 0 → ν X = 0)
    (hC : 0 < C) (hF : ∀ Y, Good ν Y → PostFacts G lam ν (rt t) B C c₁ Y) {P K κ : ℝ}
    (hP0 : 0 ≤ P) (hκ0 : 0 ≤ κ) (hP : ∀ i, ∑ Q, pw G d Ω t i Q ≤ P)
    (Vf : St V → Rec V → Finset V → Prop)
    (hε : ∀ i Q, Nontop G Q → recE ν t (rt t) (rest G d Ω t lam ν B Vf i Q) ≤
      Real.exp (-t ^ (-1 / 4 : ℝ)) * recE ν t (rt t) fun Y => fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y
        fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i)
    (f : Rec V → ℝ)
    (hf : ∀ Y, Good ν Y → f Y ≤ K * kl (post ν (rt t) Y) (post (hc G lam) (rt t) Y) +
      ∑ i, ∑ Q, κ * pw G d Ω t i Q * rest G d Ω t lam ν B Vf i Q Y) :
    recE ν t (rt t) f ≤
      (K + κ * P * (Real.exp (-t ^ (-1 / 4 : ℝ)) * (C / rt t))) * FF G lam ν t := by
  have hr := rt_pos h0 h1
  have hθ0 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg h0.le _
  have hθ1 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one h0.le h1 (by norm_num)
  set g : V → ℝ := fun i => recE ν t (rt t) fun Y => fresh ν (rt t) (t ^ (3 / 2 : ℝ)) Y
    fun X B' => small B ν (hc G lam) (rt t) (Y.add X B') i ^ 2 / lam i with hg
  set ε := Real.exp (-t ^ (-1 / 4 : ℝ)) with hεd
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    refine recE_nonneg hν.nonneg h0.le h1 hr.le fun Y hY => ?_
    exact fresh_nonneg hν.nonneg hθ0 hθ1 hY fun _ _ _ _ =>
      div_nonneg (sq_nonneg _) (hS.nonneg i)
  have hgsum : ∑ i, g i ≤ C / rt t * FF G lam ν t := by
    rw [hg, ← recE_sum]
    refine (recE_mono hν.nonneg h0.le h1 hr.le fun Y hY =>
      fresh_small_le hS hν hμs hr hC hθ0 hθ1 hF hY).trans (le_of_eq ?_)
    rw [recE_mul]
    rfl
  refine (recE_mono hν.nonneg h0.le h1 hr.le hf).trans ?_
  rw [recE_add, recE_mul, recE_sum, add_mul]
  simp only [recE_sum, recE_mul]
  refine add_le_add (le_of_eq rfl) ?_
  have h2 : ∀ i, ∑ Q, κ * pw G d Ω t i Q * recE ν t (rt t) (rest G d Ω t lam ν B Vf i Q) ≤
      κ * P * ε * g i := by
    intro i
    have h3 : ∀ Q, κ * pw G d Ω t i Q * recE ν t (rt t) (rest G d Ω t lam ν B Vf i Q) ≤
        pw G d Ω t i Q * (κ * (ε * g i)) := by
      intro Q
      by_cases hQ : Nontop G Q
      · have := mul_le_mul_of_nonneg_left (hε i Q hQ)
          (mul_nonneg hκ0 (pw_nonneg (G := G) (d := d) (t := t) hΩ i Q))
        refine this.trans (le_of_eq ?_)
        ring
      · rw [pw_eq_zero i hQ]; simp
    refine (Finset.sum_le_sum fun Q _ => h3 Q).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hP i) (mul_nonneg hκ0
      (mul_nonneg hε0 (hg0 i)))).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hgsum (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Lemma 7.3 at the costly queries of one record.** `hfail` is part (ii) of Proposition 7.1 and `hOD`
is the conclusion of Lemma 7.3 for the conditional law. -/
theorem costly_sum {Ω : V → Ord V → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hS : Sys G d lam 1) (hν : IsLaw ν) (hμs : ∀ X, hc G lam X = 0 → ν X = 0) (hL : 2 < L)
    {X₀ : V → Bool} {S E : Finset V} (hX₀ : ν X₀ ≠ 0)
    (hR : RecData G d lam ν (rt t) L CL (obs X₀ S E)) {Cl K CT : ℝ} {AT M : ℕ} (hCl : 0 < Cl)
    (hlamC : lamC d ≤ Cl / d) {ρ : St V → Fin M → ℝ} {c : St V → Fin M → V → ℝ}
    (hTF : TestFamily G d Ω t (act G lam (rt t) (obs X₀ S E)) CT AT ρ c)
    (Vf : St V → Rec V → Finset V → Prop)
    (hfail : ∀ Q, Nontop G Q → EQ G d Ω t (act G lam (rt t) (obs X₀ S E)) Q →
      ∀ X, post ν (rt t) (obs X₀ S E) X ≠ 0 →
        UQ t (occ (hc G (act G lam (rt t) (obs X₀ S E)))) (ρ Q) (c Q) X ≤ del t ^ 2 →
        avg (t ^ (3 / 2 : ℝ)) ((obs X₀ S E).S)ᶜ
          (fun B' => if Vf Q ((obs X₀ S E).add X B') B' then 1 else 0) ≤ √t / 2)
    (hOD : ∀ Cs : Set (St V), (∀ Q ∈ Cs, del t ^ 2 * √t / 2 ≤
        ∑ X, freeLaw (obs X₀ S E) (post ν (rt t) (obs X₀ S E)) X *
          UQ t (occ (hc G (act G lam (rt t) (obs X₀ S E)))) (ρ Q) (c Q) X) →
      ∀ b : V → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ L ^ 2 * Cl / d) →
        ∑ i, b i * prefSum G d Ω t (fun Q => if Q ∈ Cs then 1 else 0) i ≤
          K * kl (post ν (rt t) (obs X₀ S E)) (post (hc G lam) (rt t) (obs X₀ S E))) :
    ∑ i, bw G lam ν (rt t) L (obs X₀ S E) i * prefSum G d Ω t (fun Q =>
      if EQ G d Ω t (act G lam (rt t) (obs X₀ S E)) Q ∧ Nontop G Q ∧
        √t < fresh ν (rt t) (t ^ (3 / 2 : ℝ)) (obs X₀ S E)
          (fun X B' => if Vf Q ((obs X₀ S E).add X B') B' then 1 else 0) then 1 else 0) i ≤
      K * kl (post ν (rt t) (obs X₀ S E)) (post (hc G lam) (rt t) (obs X₀ S E)) := by
  have hY : Good ν (obs X₀ S E) := ⟨X₀, S, E, hX₀, rfl⟩
  have h2 := hOD {Q | EQ G d Ω t (act G lam (rt t) (obs X₀ S E)) Q ∧ Nontop G Q ∧
      √t < fresh ν (rt t) (t ^ (3 / 2 : ℝ)) (obs X₀ S E)
        (fun X B' => if Vf Q ((obs X₀ S E).add X B') B' then 1 else 0)} ?_
    (bw G lam ν (rt t) L (obs X₀ S E)) fun i =>
      ⟨bw_nonneg hS.nonneg ν _ L _ i,
        bw_le hS hν hμs (rt_pos h0 h1).le hL hY hR hCl hlamC i⟩
  · refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext Q
    exact ite_iff _ _ Iff.rfl
  · rintro Q ⟨hE, hQ, hcost⟩
    rw [sum_freeLaw _ _ _ fun X => UQ_free t _ _
      (fun k v hv => hTF.c_free Q k v (act_known hv)) X]
    exact deficit_of_costly hν (Real.rpow_nonneg h0.le _)
      (Real.rpow_le_one h0.le h1 (by norm_num)) hY (Vf Q) _
      (UQ_nonneg t _ (hTF.rho_nonneg Q) _) (hfail Q hQ hE) hcost

theorem FF_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hS : Sys G d lam 1) (hν : IsLaw ν)
    (hμs : ∀ X, hc G lam X = 0 → ν X = 0) : 0 ≤ FF G lam ν t := by
  have hμ := (hc_isLaw G hS.nonneg).nonneg
  unfold FF Frem
  exact recE_nonneg hν.nonneg h0.le h1 (rt_pos h0 h1).le fun Y hY =>
    Shared.kl_nonneg_of_ac (post_isLaw hν.nonneg hY) (post_isLaw hμ (good_mono hμs hY))
      (post_supp hμ hμs (good_mono hμs hY))

/-- The row sums of the prefix weights are at most a power of `δ⁻¹`. -/
theorem row_sum_le (hSt : StaticWalkSums) {Ω : V → Ord V → ℝ} {t : ℝ} (hS : Sys G d lam 1)
    (hΩ : IsOrd Ω) (hJ : (lB t : ℝ) * JB t ≤ 20 * (del t)⁻¹ ^ 1004) (i : V) :
    ∑ Q, pw G d Ω t i Q ≤ 30 * (del t)⁻¹ ^ 1004 := by
  refine (sum_pw_le hSt hS.two_le hS.degree_le hΩ i).trans ?_
  have h1 : 0 ≤ (lB t : ℝ) * JB t := by positivity
  have h2 := mul_le_mul hJ (aa_le hS.two_le) (by unfold aa; positivity) (h1.trans hJ)
  linarith

end OneRecord

/-- **Proposition 7.4.** -/
theorem badRowCost (hBT : BlockTests) (hSR : SecondRoundMean) (hOD : OccupationDeficit)
    (hW : WeightedSplit) (hSt : StaticWalkSums) (hB : PosteriorBridge) (hL : LargeMarginals)
    (hI : InfluenceBound) (hC : SubcriticalInfluence) (hM : MarginalBounds) : BadRowCost := by
  obtain ⟨B, C, c₁, -, hC0, hc₁, hfacts⟩ := postFacts hB hW hI hC hM
  obtain ⟨L, CL, hL2, hCL, hrec⟩ := recData hB hL hM
  obtain ⟨Cl, hCl, hlamC⟩ := lamC_le_of hM
  obtain ⟨CT, T₁, AT, hCT, hT₁, hBT⟩ := hBT
  obtain ⟨CS, hCS, hSR⟩ := hSR
  obtain ⟨CO, T₂, AO, hCO, hT₂, hOD⟩ := hOD (L ^ 2 * Cl) CT AT (by positivity) hCT
  obtain ⟨T₃, hT₃, hT₃1, hJ⟩ := lB_mul_JB_le
  refine ⟨CL + 3 / c₁ * CO + 30 * (3 / c₁) * (2 * L + 3) * (CS + C) + 180 * (3 / c₁) * C,
    min (min T₁ T₂) (min T₃ (1 / 4)), AO + 1031, by positivity, by positivity, ?_⟩
  intro V _ _ G d lam ν Ω t h0 hT hS hν hOrd
  have htT₁ : t ≤ T₁ := hT.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htT₂ : t ≤ T₂ := hT.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htT₃ : t ≤ T₃ := hT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ 1 / 4 := hT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := by linarith
  have hΩ := isOrd_of_ordOK hOrd
  have hd := del_pos h0 ht1
  have hr := rt_pos h0 ht1
  have hr1 := rt_le_one h0 ht1
  have hθ0 : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg h0.le _
  have hθt : t ^ (3 / 2 : ℝ) ≤ t := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 ht1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rwa [Real.rpow_one] at this
  have hνL := hν.toIsLaw
  have hμs : ∀ X, hc G lam X = 0 → ν X = 0 := fun X h =>
    hν.supp X ((hc_eq_zero G hS.nonneg X).1 h)
  have hfeas : ∀ X, ν X ≠ 0 → hcW G lam X ≠ 0 := fun X h h' => h (hν.supp X h')
  have hF := fun Y hY => hfacts V G d lam ν (rt t) hS hν hr hr1 Y hY
  obtain ⟨M, Vf, ρ, c, hthin, hfail, htest⟩ := hBT V G d lam Ω t h0 htT₁ hS hOrd trivial
  have hP0 : 0 ≤ 30 * (del t)⁻¹ ^ 1004 := by positivity
  have hP := row_sum_le hSt hS hΩ (hJ t h0 htT₃)
  have hF0 := FF_nonneg h0 ht1 hS hνL hμs
  refine (average_bound (K := CL + 3 / c₁ * (del t)⁻¹ ^ 24 * (CO * (del t)⁻¹ ^ AO / √t +
      30 * (del t)⁻¹ ^ 1004 * (2 * L * (CS * t ^ (3 / 2 : ℝ) / rt t + C) +
        3 * (CS * (t ^ (3 / 2 : ℝ)) ^ 2 / rt t ^ 3 + √t * (C / rt t)))))
    (κ := 3 * (3 / c₁) * (del t)⁻¹ ^ 24) hΩ h0 ht1 hS hνL hμs hC0 hF hP0 (by positivity) hP Vf
    (fun i Q hQ => rest_le h0 ht1 hS hνL Vf i Q fun X W E hX => hthin Q hQ X W E (hfeas X hX))
    _ fun Y hY => ?_).trans
    (mul_le_mul_of_nonneg_right
      (total_scale h0 ht1 hCL (by positivity) hCO hCS hC0 (by linarith)) hF0)
  have hR := hrec V G d lam ν (rt t) hS hν hr.le Y hY
  obtain ⟨X₀, S, E, hX₀, rfl⟩ := hY
  obtain ⟨-, hsub, hkl, -, -, -, -⟩ := hB V G d lam ν (rt t) hS hν hr.le X₀ S E hX₀
  have hSℓ : Sys G d (act G lam (rt t) (obs X₀ S E)) 1 :=
    sys_mono (act_sys hS _ _) (Real.exp_le_one_iff.2 (by linarith))
  have hTF := htest X₀ S E (hfeas X₀ hX₀)
  refine record_bound hΩ h0 ht1 hS hνL hμs hL2 hC0 hc₁ hF ⟨X₀, S, E, hX₀, rfl⟩ hR hP0 hP ?_ Vf
    (costly_sum h0 ht1 hS hνL hμs hL2 hX₀ hR hCl (hlamC d hS.two_le) hTF Vf ?_ ?_)
  · obtain ⟨u, v, h2, -, h3, h4⟩ := hSR V G d lam ν (rt t) _ hS hν hr hr1 hθ0
      (by linarith : t ^ (3 / 2 : ℝ) ≤ 1 / 2) X₀ S E hX₀
    exact ⟨u, v, h2, h3, h4⟩
  · intro Q hQ hE X hX hU
    obtain ⟨h3, h4⟩ := post_ne_zero hX
    have h5 := hfail Q hQ X (obs X₀ S E).S (obs X₀ S E).R (hfeas X h3)
    simp only [← add_eq_obs h4, obs_of_compat h4] at h5
    exact h5 hE hU
  · intro Cs hCs b hb
    have h2 := hOD V G d _ _ Ω t h0 htT₂ hSℓ hsub hΩ M _ _ hTF Cs hCs b hb
    rwa [hkl] at h2

end CriticalMixing.HardCoreUpper.Rounds
