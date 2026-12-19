import CriticalMixing.HardCore.Upper.Candidates.Pinned

/-!
# The loss (8.5) at the query

`val_le` is the relative bound for the marginals, `Z_le` propagates it through the first `R + 2` levels,
and `loss_le` adds the closed form of the tree calculation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Candidates

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {t : ℝ} {lam : V → ℝ}
  {F : Finset V} {Q : St V}

/-! ## Fixed orders -/

theorem Z_zero (Ω : V → Ord V → ℝ) (ℓ : V → ℝ) (Q : St V) : Z G Ω ℓ 0 Q ≤ 1 := by
  simp only [Z, Zg]; split_ifs <;> norm_num

theorem Z_succ (ρ₀ : V → Ord V) (ℓ : V → ℝ) (k : ℕ) (Q : St V) :
    Z G (detOrd ρ₀) ℓ (k + 1) Q = ∑ u ∈ G.neighborFinset Q.2,
      Kc G ℓ Q (child G (ρ₀ Q.2) Q u) * Z G (detOrd ρ₀) ℓ k (child G (ρ₀ Q.2) Q u) := by
  simp [Z, Zg, detOrd]

theorem Z_nonneg (ρ₀ : V → Ord V) (ℓ : V → ℝ) (k : ℕ) (Q : St V) : 0 ≤ Z G (detOrd ρ₀) ℓ k Q := by
  induction k generalizing Q with
  | zero => simp only [Z, Zg]; split_ifs <;> norm_num
  | succ k ih =>
    rw [Z_succ]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (Real.sqrt_nonneg _) (ih _)

theorem isOrd_detOrd (ρ₀ : V → Ord V) : IsOrd (detOrd ρ₀) := fun v =>
  ⟨fun ρ => by unfold detOrd; split_ifs <;> norm_num, by simp [detOrd]⟩

/-! ## The first levels -/

section Levels

variable {F' : Finset V} {Pj : List V} {ρ₀ : V → Ord V} {fh : V → ℝ} {C : ℝ}

/-- The removed vertex has marginal zero. -/
theorem val_removed (hW : WeitzRecursion) (h : Regular G d t lam F Q) (hl : ∀ v, 0 ≤ lam v)
    (hP : Pin G d t lam F Q F' Pj) :
    (testEnv G d t lam F Q).val ρ₀ (fld (freeAct lam (rt t) F') fh) Pj = 0 := by
  obtain ⟨u, q, rfl⟩ := List.exists_cons_of_ne_nil hP.good.ne_nil
  rw [Env.val_rec hW (act_nonneg hl) hP.good.2, Env.cut_qry h.ok.disj hP.good,
    act_off (hP.removed u q rfl), par_zero]

/-- The marginals in the first levels exceed the ideal ones by a small relative amount at most. -/
theorem val_le (hT : TreeCmp C) (hC : 0 < C) (hW : WeitzRecursion) (h : Regular G d t lam F Q)
    (ht : 0 < t) (ht' : t ≤ del t ^ 160) (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d)
    (hP : Pin G d t lam F Q F' Pj) (hh : ∀ v, |fh v| ≤ rt t / 2) {p₀ : List V}
    (hg : (testEnv G d t lam F Q).Good p₀) (hlen : p₀.length ≤ RB d t + 3)
    (h0 : ¬Pj <:+ p₀ ∨ p₀ = Pj) :
    (testEnv G d t lam F Q).val ρ₀ (fld (freeAct lam (rt t) F') fh) p₀ ≤
      (1 + 864 * C * del t ^ 50) * ideal d Pj p₀ := by
  rcases h0 with h0 | rfl
  swap
  · rw [val_removed hW h hl hP, ideal_self, mul_zero]
  have h1 := val_close (ρ₀ := ρ₀) hT hC hW h ht ht' hl hl' hP hh hg hlen h0
  obtain ⟨h2, h3⟩ := Env.val_mem (E := testEnv G d t lam F Q) (ρ₀ := ρ₀)
    (ℓ := fld (freeAct lam (rt t) F') fh) hW (act_nonneg hl) h.two_le
    (act_le h.two_le ht hl hl' hh) p₀
  obtain ⟨h4, h5⟩ := ideal_mem h.two_le Pj p₀
  have h6 := abs_sub_le_msg h.two_le h2 h3 h4 h5
  have h7 := half_le_ideal h.two_le h0
  have hb := inv_d_pos h.two_le
  have hδ : 0 < del t ^ 50 := pow_pos h.del_pos _
  set v := (testEnv G d t lam F Q).val ρ₀ (fld (freeAct lam (rt t) F') fh) p₀
  set w := ideal d Pj p₀
  have h8 : v - w ≤ 1 / d * (432 * C * del t ^ 50) := by
    calc v - w ≤ |v - w| := le_abs_self _
      _ ≤ 36 / d * |msg d v - msg d w| := h6
      _ = 1 / d * (36 * |msg d v - msg d w|) := by ring
      _ ≤ 1 / d * (36 * (C * (12 * del t ^ 50))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hb.le
      _ = 1 / d * (432 * C * del t ^ 50) := by ring
  have h9 : 1 / (d : ℝ) * (432 * C * del t ^ 50) ≤ 864 * C * del t ^ 50 * w := by
    have : 0 ≤ 864 * C * del t ^ 50 := mul_nonneg (mul_nonneg (by norm_num) hC.le) hδ.le
    calc 1 / (d : ℝ) * (432 * C * del t ^ 50) = 864 * C * del t ^ 50 * (1 / d / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 this
  linarith

/-- The relative error accumulates along the first levels. -/
theorem Z_le (hT : TreeCmp C) (hC : 0 < C) (hW : WeitzRecursion) (h : Regular G d t lam F Q)
    (ht : 0 < t) (ht' : t ≤ del t ^ 160) (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d)
    (hP : Pin G d t lam F Q F' Pj) (hh : ∀ v, |fh v| ≤ rt t / 2) (k : ℕ) {p : List V}
    (hg : (testEnv G d t lam F Q).Good p) (hlen : p.length + k = RB d t + 3)
    (h0 : ¬Pj <:+ p ∨ p = Pj) :
    Z G (detOrd ρ₀) (fld (freeAct lam (rt t) F') fh) k ((testEnv G d t lam F Q).qry ρ₀ p) ≤
      (1 + 864 * C * del t ^ 50) ^ k * idealZ d Pj p := by
  set E := testEnv G d t lam F Q with hEdef
  set ℓ := fld (freeAct lam (rt t) F') fh with hℓdef
  have hE : E.OK := h.ok
  have hℓ : ∀ v, 0 ≤ ℓ v := act_nonneg hl
  have hη : 0 < 1 + 864 * C * del t ^ 50 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 864) hC) (pow_pos h.del_pos 50)
    linarith
  set η := 1 + 864 * C * del t ^ 50 with hηdef
  induction k generalizing p with
  | zero =>
    have h1 : ¬p <:+ Pj := fun h1 => by
      have := h1.length_le
      have := hP.length_le
      omega
    rw [pow_zero, one_mul, idealZ, ite_eq_right h1]
    exact Z_zero _ _ _
  | succ k ih =>
    obtain ⟨u, q, rfl⟩ := List.exists_cons_of_ne_nil hg.ne_nil
    have e : G.neighborFinset (E.qry ρ₀ (u :: q)).2 = G.neighborFinset u :=
      Env.nbrs_qry (E := E) hg.2
    rw [Z_succ, e, Env.qry_snd hg.2]
    have hterm : ∀ i, Kc G ℓ (E.qry ρ₀ (u :: q)) (E.qry ρ₀ (i :: u :: q)) =
        √(E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)) := fun i => rfl
    have hchild : ∀ i, child G (ρ₀ u) (E.qry ρ₀ (u :: q)) i = E.qry ρ₀ (i :: u :: q) := fun i => rfl
    simp only [hchild, hterm]
    rcases h0 with h0 | h0
    swap
    · have hz : E.val ρ₀ ℓ (u :: q) = 0 := h0 ▸ val_removed hW h hl hP
      rw [h0, idealZ_self, mul_zero, ← h0]
      simp [hz]
    have hsafe := h.safe (n := 1) hg (by simp only [List.length_cons] at hlen ⊢; omega)
    have hsub : ∑ i ∈ G.neighborFinset u, √(E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)) *
          Z G (detOrd ρ₀) ℓ k (E.qry ρ₀ (i :: u :: q)) =
        ∑ i ∈ E.slots (u :: q), √(E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)) *
          Z G (detOrd ρ₀) ℓ k (E.qry ρ₀ (i :: u :: q)) := by
      symm
      refine Finset.sum_subset (Env.slots_subset u q) fun i hi hi' => ?_
      rw [SimpleGraph.mem_neighborFinset] at hi
      rw [Env.val_not_slot hW hℓ hg.2 hi hi']
      simp
    have hrec : ∑ i ∈ E.slots (u :: q), √(ideal d Pj (u :: q) * ideal d Pj (i :: u :: q)) *
        idealZ d Pj (i :: u :: q) = idealZ d Pj (u :: q) :=
      idealZ_rec hE hP.good (by simp) hsafe.2.1 h0
    rw [hsub, ← hrec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hgi : E.Good (i :: u :: q) := hsafe.2.2 i hi
    have h0i : ¬Pj <:+ i :: u :: q ∨ i :: u :: q = Pj := by
      by_cases h5 : Pj <:+ i :: u :: q
      · rcases List.suffix_cons_iff.1 h5 with h6 | h6
        exacts [Or.inr h6.symm, absurd h6 h0]
      · exact Or.inl h5
    have hlen' : (i :: u :: q).length + k = RB d t + 3 := by
      simp only [List.length_cons] at hlen ⊢; omega
    have h1 := ih hlen' h0i hgi
    have h2 := val_le (ρ₀ := ρ₀) hT hC hW h ht ht' hl hl' hP hh hg (by omega) (Or.inl h0)
    have h3 := val_le (ρ₀ := ρ₀) hT hC hW h ht ht' hl hl' hP hh hgi (by omega) h0i
    have h4 : 0 ≤ E.val ρ₀ ℓ (i :: u :: q) := (Env.pr_mem_Icc _ hℓ _).1
    have h5 := (ideal_mem h.two_le Pj (u :: q)).1
    have h6 := (ideal_mem h.two_le Pj (i :: u :: q)).1
    have h7 : √(E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)) ≤
        η * √(ideal d Pj (u :: q) * ideal d Pj (i :: u :: q)) := by
      rw [← Real.sqrt_sq hη.le, ← Real.sqrt_mul (sq_nonneg η)]
      refine Real.sqrt_le_sqrt ?_
      calc E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)
          ≤ (η * ideal d Pj (u :: q)) * (η * ideal d Pj (i :: u :: q)) :=
            mul_le_mul h2 h3 h4 (mul_nonneg hη.le h5)
        _ = η ^ 2 * (ideal d Pj (u :: q) * ideal d Pj (i :: u :: q)) := by ring
    calc √(E.val ρ₀ ℓ (u :: q) * E.val ρ₀ ℓ (i :: u :: q)) *
          Z G (detOrd ρ₀) ℓ k (E.qry ρ₀ (i :: u :: q))
        ≤ (η * √(ideal d Pj (u :: q) * ideal d Pj (i :: u :: q))) *
            (η ^ k * idealZ d Pj (i :: u :: q)) :=
          mul_le_mul h7 h1 (Z_nonneg _ _ _ _) (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ = η ^ (k + 1) * (√(ideal d Pj (u :: q) * ideal d Pj (i :: u :: q)) *
            idealZ d Pj (i :: u :: q)) := by rw [pow_succ]; ring

end Levels

/-! ## The final estimate -/

theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : N * x ≤ 1) :
    (1 + x) ^ N ≤ 1 + 2 * (N * x) := by
  have h0 : 0 ≤ N * x := by positivity
  have h1 : (1 + x) ^ N ≤ Real.exp (N * x) := by
    rw [Real.exp_natCast_mul]
    gcongr
    rw [add_comm]; exact Real.add_one_le_exp x
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := N * x) (by rwa [abs_of_nonneg h0])
  have h3 := (abs_le.1 h2).2
  nlinarith

/-- The numerical comparison with the lower score. `j` is the distance to the removed vertex. -/
theorem score_le (hd : 2 ≤ d) (h0 : 0 < del t) (h1 : del t ≤ 1 / 10)
    (hd' : (d : ℝ) ≤ (del t)⁻¹ ^ 2) {C : ℝ} (hC : 0 < C) (hCδ : 13824 * C * del t ≤ 1)
    (s : Bool) {j : ℕ} (hj : j + (if s then 1 else 0) = RB d t) {z : ℝ} (hz : 0 ≤ z)
    (hzle : z ≤ (1 + 864 * C * del t ^ 50) ^ (RB d t + 2) * ZT (1 / d) j) :
    wS d t s ≤ 1 - z ^ 2 := by
  obtain ⟨hR2, hR1, hR12, hR, -⟩ := RB_bounds hd h0 (by linarith) hd'
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb0 := inv_d_pos hd
  have hb1 := inv_d_le hd
  have hj1 : 1 ≤ j := by split_ifs at hj <;> omega
  have hjR : RB d t - 1 ≤ j := by split_ifs at hj <;> omega
  have hjR' : j ≤ RB d t := by split_ifs at hj <;> omega
  set δ := del t with hδ
  set η := 864 * C * δ ^ 50 with hη
  set R := RB d t with hRdef
  set w := (1 / (d : ℝ)) ^ j with hw
  have hη0 : 0 ≤ η := by have := pow_pos h0 50; positivity
  have hw0 : 0 < w := pow_pos hb0 j
  -- the size of `w`
  have hw8 : w ≤ δ ^ 8 := by
    rw [hw, div_pow, one_pow, div_le_iff₀ (pow_pos hd0 j)]
    exact hR1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hjR)
      (pow_nonneg h0.le _))
  have hw12 : δ ^ 12 ≤ w := by
    rw [hw, div_pow, one_pow, le_div_iff₀ (pow_pos hd0 j)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hjR')
      (pow_nonneg h0.le _)).trans hR12
  -- the size of the error
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  have hN : (((R + 2) * 2 : ℕ) : ℝ) * η ≤ δ ^ 13 / 4 := by
    have e1 : (((R + 2) * 2 : ℕ) : ℝ) ≤ 4 * R := by push_cast; linarith
    calc (((R + 2) * 2 : ℕ) : ℝ) * η ≤ 4 * R * η := mul_le_mul_of_nonneg_right e1 hη0
      _ = 13824 * C * δ * (δ ^ 12 * R) * (δ ^ 24 * δ ^ 13) / 4 := by rw [hη]; ring
      _ ≤ 1 * 1 * (1 * δ ^ 13) / 4 := by
          have e2 : δ ^ 24 ≤ 1 := pow_le_one₀ h0.le (by linarith)
          have e3 : 0 < δ ^ 13 := pow_pos h0 _
          have e4 : 0 < δ ^ 24 := pow_pos h0 _
          have e5 : 0 ≤ δ ^ 12 * R := mul_nonneg (pow_nonneg h0.le _) (by linarith)
          gcongr
      _ = δ ^ 13 / 4 := by ring
  have hN1 : (((R + 2) * 2 : ℕ) : ℝ) * η ≤ 1 := by
    have : δ ^ 13 ≤ 1 := pow_le_one₀ h0.le (by linarith)
    linarith
  have hpow := one_add_pow_le hη0 ((R + 2) * 2) hN1
  -- the square of the mass
  have hZ0 := ZT_nonneg hb0 hb1 j
  have hZ2 := ZT_sq_le hb0 hb1 hj1
  rw [← hw] at hZ2
  have hwδ : 2 * w ≤ δ / 2 := by
    have e1 : δ ^ 8 ≤ δ ^ 2 := pow_le_pow_of_le_one h0.le (by linarith) (by norm_num)
    nlinarith
  have hA : 1 ≤ (1 + 1 / (d : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  set A := (1 + 1 / (d : ℝ)) ^ 2 with hAdef
  have hAw : 0 < A * w := mul_pos (by linarith) hw0
  have hZ1 : ZT (1 / d) j ^ 2 ≤ 1 := by
    have : 0 ≤ A * w * (1 - 2 * w) := mul_nonneg hAw.le (by linarith)
    linarith
  have hz2 : z ^ 2 ≤ ZT (1 / d) j ^ 2 + 2 * ((((R + 2) * 2 : ℕ) : ℝ) * η) := by
    calc z ^ 2 ≤ ((1 + η) ^ (R + 2) * ZT (1 / d) j) ^ 2 := pow_le_pow_left₀ hz hzle 2
      _ = (1 + η) ^ ((R + 2) * 2) * ZT (1 / d) j ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 + 2 * ((((R + 2) * 2 : ℕ) : ℝ) * η)) * ZT (1 / d) j ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ ≤ ZT (1 / d) j ^ 2 + 2 * ((((R + 2) * 2 : ℕ) : ℝ) * η) := by
          have : 0 ≤ 2 * ((((R + 2) * 2 : ℕ) : ℝ) * η) := by positivity
          nlinarith
  -- the score
  have hwS : wS d t s = (1 - δ) * (A * w) := by
    have e1 : (d : ℝ) ^ (if s then 1 else 0) / (d : ℝ) ^ R = w := by
      rw [hw, ← hj, pow_add, div_pow, one_pow]
      have : (d : ℝ) ^ (if s then 1 else 0) ≠ 0 := pow_ne_zero _ hd0.ne'
      have : (d : ℝ) ^ j ≠ 0 := pow_ne_zero _ hd0.ne'
      field_simp
    have e2 : aa d = 1 + 1 / (d : ℝ) := by unfold aa; field_simp
    rw [wS, mul_div_assoc, e1, e2, mul_assoc]
  rw [hwS]
  have hroom : δ ^ 13 / 2 ≤ A * w * (δ - 2 * w) := by
    calc δ ^ 13 / 2 = 1 * δ ^ 12 * (δ / 2) := by ring
      _ ≤ A * w * (δ - 2 * w) := by
          refine mul_le_mul (mul_le_mul hA hw12 (pow_nonneg h0.le _) (by linarith)) (by linarith)
            (by linarith) hAw.le
  nlinarith

/-- The loss at the query when the candidate `z` is pinned to `s`, for every depth `k ≥ R + 2`. -/
theorem loss_le {C : ℝ} (hT : TreeCmp C) (hC : 0 < C) (hW : WeitzRecursion) (hM : WalkContraction)
    (h : Regular G d t lam F Q) (ht : 0 < t) (ht' : t ≤ del t ^ 160) (hCδ : 13824 * C * del t ≤ 1)
    (hl : ∀ v, 0 ≤ lam v) (hl' : ∀ v, lam v ≤ lamC d) {z : V} (hz : z ∈ cand G d t F Q) (s : Bool)
    (ρ₀ : V → Ord V) {fh : V → ℝ} (hh : ∀ v, |fh v| ≤ rt t / 2) {k : ℕ} (hk : RB d t + 2 ≤ k) :
    wS d t s ≤
      1 - Z G (detOrd ρ₀) (fld (freeAct lam (rt t) (pinFree G F z s)) fh) k Q ^ 2 := by
  obtain ⟨Pj, hP, hlen⟩ := pin_of_cand h hz s
  set ℓ := fld (freeAct lam (rt t) (pinFree G F z s)) fh with hℓ
  have hSys : Sys G d ℓ 1 :=
    ⟨h.two_le, h.degree_le, act_nonneg hl, fun v => by
      rw [one_mul]; exact act_le h.two_le ht hl hl' hh v⟩
  have hmono : Z G (detOrd ρ₀) ℓ k Q ≤ Z G (detOrd ρ₀) ℓ (RB d t + 2) Q := by
    induction hk with
    | refl => exact le_rfl
    | step _ ih => exact ((hM V G d ℓ _ hSys (isOrd_detOrd ρ₀) Q h.nontop).2 _).2.1.trans ih
  have hroot : [Q.2] <:+ Pj := by
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hP.good.2
    exact ⟨ys, hys.symm⟩
  have hnot : ¬Pj <:+ [Q.2] := fun h' => by
    have h1 := h'.length_le
    have h2 := hP.two_le
    simp at h1
    omega
  have h1 := Z_le (ρ₀ := ρ₀) (fh := fh) hT hC hW h ht ht' hl hl' hP hh (RB d t + 2) h.good_root
    (by simp only [List.length_cons, List.length_nil]; omega) (Or.inl hnot)
  rw [idealZ, ite_eq_left hroot] at h1
  have hlen1 : Pj.length - [Q.2].length + (if s then 1 else 0) = RB d t := by
    have := hP.two_le
    simp only [List.length_cons, List.length_nil]
    omega
  exact score_le h.two_le h.del_pos h.del_le h.d_le hC hCδ s hlen1 (Z_nonneg _ _ _ _)
    (hmono.trans h1)

end CriticalMixing.HardCoreUpper.Candidates
