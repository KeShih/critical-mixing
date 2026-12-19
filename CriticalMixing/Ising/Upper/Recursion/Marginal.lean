import CriticalMixing.Ising.Upper.Interfaces
import CriticalMixing.Ising.Upper.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The marginal recursion (3.1)

`part J G S τ g` is the partition function of the pinned Ising model. Deleting a free vertex `i`, its
half-log-odds are `g i` plus half the logarithm of the ratio of the partition functions of `G - i` with
fields `+J` and `-J` at the neighbours of `i`. Switching one neighbour at a time gives (3.1).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The partition function of the pinned Ising model. -/
def part (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (g : V → ℝ) : ℝ :=
  ∑ σ, pinWeight J G S τ g σ

variable {J : Sym2 V → ℝ} {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}

theorem part_pos (g : V → ℝ) : 0 < part J G S τ g := sum_pinWeight_pos

theorem smean_pinLaw (g : V → ℝ) (j : V) :
    smean (pinLaw J G S τ g) j =
      (∑ σ, pinWeight J G S τ g σ * spin (σ j)) / part J G S τ g := by
  unfold smean pinLaw gibbs part
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-! ### The effect of one field -/

theorem exp_mul_spin (c : ℝ) (b : Bool) :
    Real.exp (c * spin b) = Real.cosh c + spin b * Real.sinh c := by
  cases b
  · simp [spin, ← Real.cosh_sub_sinh, sub_eq_add_neg]
  · simp [spin, Real.cosh_add_sinh]

/-- A shift of the field at one vertex. -/
theorem part_shift (g : V → ℝ) (j : V) (c : ℝ) :
    part J G S τ (fun v => g v + if v = j then c else 0) =
      part J G S τ g * (Real.cosh c + smean (pinLaw J G S τ g) j * Real.sinh c) := by
  have hw : ∀ σ, pinWeight J G S τ (fun v => g v + if v = j then c else 0) σ =
      pinWeight J G S τ g σ * Real.cosh c + pinWeight J G S τ g σ * spin (σ j) * Real.sinh c := by
    intro σ
    unfold pinWeight
    split_ifs with h
    · have e : ∑ v, (g v + if v = j then c else 0) * spin (σ v) =
          ∑ v, g v * spin (σ v) + c * spin (σ j) := by
        simp [add_mul, Finset.sum_add_distrib, ite_mul]
      rw [e, ← add_assoc, Real.exp_add, exp_mul_spin]; ring
    · simp
  have hZ := (part_pos (J := J) (G := G) (S := S) (τ := τ) g).ne'
  rw [smean_pinLaw]
  conv_lhs => unfold part
  simp_rw [hw]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change part J G S τ g * _ + _ = _
  field_simp

theorem abs_tanh_mul_lt {c m : ℝ} (hm : |m| ≤ 1) : |Real.tanh c * m| < 1 := by
  rw [abs_mul]
  calc |Real.tanh c| * |m| ≤ |Real.tanh c| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ < 1 := by rw [mul_one]; exact Real.abs_tanh_lt_one c

/-- Switching the field at one vertex from `-c` to `c`. -/
theorem log_part_switch (g : V → ℝ) (j : V) (c : ℝ) :
    Real.log (part J G S τ fun v => g v + if v = j then c else 0) -
        Real.log (part J G S τ fun v => g v + if v = j then -c else 0) =
      2 * Real.artanh (Real.tanh c * smean (pinLaw J G S τ g) j) := by
  have hM := abs_smean_le_one (pinLaw_isLaw (J := J) (G := G) (S := S) (τ := τ) (a := g)) j
  have ht := abs_lt.1 (abs_tanh_mul_lt (c := c) hM)
  have hZ := part_pos (J := J) (G := G) (S := S) (τ := τ) g
  have hc := Real.cosh_pos c
  have e1 : Real.cosh c + smean (pinLaw J G S τ g) j * Real.sinh c =
      Real.cosh c * (1 + Real.tanh c * smean (pinLaw J G S τ g) j) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have e2 : Real.cosh (-c) + smean (pinLaw J G S τ g) j * Real.sinh (-c) =
      Real.cosh c * (1 - Real.tanh c * smean (pinLaw J G S τ g) j) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_neg, Real.sinh_neg]; field_simp; ring
  have h1 : (0 : ℝ) < 1 + Real.tanh c * smean (pinLaw J G S τ g) j := by linarith
  have h2 : (0 : ℝ) < 1 - Real.tanh c * smean (pinLaw J G S τ g) j := by linarith
  rw [part_shift, part_shift, e1, e2, Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
    Real.log_div h1.ne' h2.ne', Real.log_mul hZ.ne' (by positivity),
    Real.log_mul hZ.ne' (by positivity), Real.log_mul hc.ne' h1.ne', Real.log_mul hc.ne' h2.ne']
  ring

/-! ### Deleting a vertex -/

theorem energy_eq_sum (J : Sym2 V → ℝ) (G : SimpleGraph V) (σ : V → Bool) :
    energy J G σ = ∑ e : Sym2 V, if e ∈ G.edgeSet then J e * bond σ e else 0 := by
  unfold energy
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e; simp

/-- The coupling of `i` to `v`, zero for nonneighbours. -/
def toward (J : Sym2 V → ℝ) (G : SimpleGraph V) (i v : V) : ℝ := if G.Adj i v then J s(i, v) else 0

theorem energy_delete (J : Sym2 V → ℝ) (G : SimpleGraph V) (i : V) (σ : V → Bool) :
    energy J G σ = energy J (G.deleteIncidenceSet i) σ +
      spin (σ i) * ∑ v, toward J G i v * spin (σ v) := by
  rw [energy_eq_sum, energy_eq_sum]
  have h1 : ∀ e : Sym2 V, (if e ∈ G.edgeSet then J e * bond σ e else 0) =
      (if e ∈ (G.deleteIncidenceSet i).edgeSet then J e * bond σ e else 0) +
        if e ∈ G.edgeSet ∧ i ∈ e then J e * bond σ e else 0 := by
    intro e
    have : e ∈ (G.deleteIncidenceSet i).edgeSet ↔ e ∈ G.edgeSet ∧ i ∉ e := by
      rw [SimpleGraph.edgeSet_deleteIncidenceSet, SimpleGraph.incidenceSet]
      simp only [Set.mem_sdiff, Set.mem_sep_iff]; tauto
    by_cases h2 : e ∈ G.edgeSet <;> by_cases h3 : i ∈ e <;> simp [this, h2, h3]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib,
    ← Finset.sum_filter (fun e => e ∈ G.edgeSet ∧ i ∈ e), Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl) ?_
  have h2 : ∀ v, spin (σ i) * (toward J G i v * spin (σ v)) =
      if G.Adj i v then J s(i, v) * bond σ s(i, v) else 0 := fun v => by
    unfold toward; split_ifs <;> simp [bond]; ring
  rw [Finset.sum_congr rfl fun v _ => h2 v, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun v _ => s(i, v)) ?_ ?_ ?_ fun _ _ => rfl
  · intro v hv; simpa using hv
  · intro v _ w _ h
    rcases Sym2.eq_iff.1 h with h | h
    exacts [h.2, h.2.trans h.1]
  · intro e he
    obtain ⟨he1, he2⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 he2
    exact ⟨v, by simpa using he1, rfl⟩

theorem energy_update (J : Sym2 V → ℝ) (G : SimpleGraph V) (i : V) (σ : V → Bool) (b : Bool) :
    energy J (G.deleteIncidenceSet i) (Function.update σ i b) =
      energy J (G.deleteIncidenceSet i) σ := by
  rw [energy_eq_sum, energy_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e with | _ v w => ?_
  by_cases h : (G.deleteIncidenceSet i).Adj v w
  · have h' := SimpleGraph.deleteIncidenceSet_adj.1 h
    simp [bond, Function.update_of_ne h'.2.1, Function.update_of_ne h'.2.2]
  · simp [h]

/-- Summing over the spin at `i` first. -/
theorem two_mul_sum_update (i : V) (F : (V → Bool) → ℝ) :
    2 * ∑ σ, F σ = ∑ σ, (F (Function.update σ i true) + F (Function.update σ i false)) := by
  have hinv : Function.Involutive fun σ : V → Bool => Function.update σ i (!σ i) := fun σ => by
    simp
  have h : ∑ σ, F σ = ∑ σ : V → Bool, F (Function.update σ i (!σ i)) :=
    (Equiv.sum_comp (hinv.toPerm _) F).symm
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases h2 : σ i
  · have : Function.update σ i false = σ := by rw [← h2, Function.update_eq_self]
    rw [this]; simp [add_comm]
  · have : Function.update σ i true = σ := by rw [← h2, Function.update_eq_self]
    rw [this]; simp

/-- The partition function of `G - i` without the spin at `i`, up to the factor `2`. -/
def cavity (J : Sym2 V → ℝ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (i : V) (h : V → ℝ) :
    ℝ := ∑ σ, if Agree S σ τ then Real.exp (energy J (G.deleteIncidenceSet i) σ +
      ∑ v ∈ univ.erase i, h v * spin (σ v)) else 0

theorem agree_update {i : V} (hi : i ∉ S) (σ : V → Bool) (b : Bool) :
    Agree S (Function.update σ i b) τ ↔ Agree S σ τ := by
  refine forall₂_congr fun v hv => ?_
  rw [Function.update_of_ne fun h : v = i => hi (h ▸ hv)]

theorem sum_erase_update {i : V} (h : V → ℝ) (σ : V → Bool) (b : Bool) :
    ∑ v ∈ univ.erase i, h v * spin (Function.update σ i b v) =
      ∑ v ∈ univ.erase i, h v * spin (σ v) :=
  Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

theorem cavity_pos {i : V} (h : V → ℝ) : 0 < cavity J G S τ i h := by
  refine Finset.sum_pos' (fun σ _ => by split_ifs <;> positivity) ⟨τ, mem_univ _, ?_⟩
  rw [ite_eq_left (Agree.refl S τ)]; positivity

theorem pinWeight_update {i : V} (hi : i ∉ S) (g : V → ℝ) (σ : V → Bool) (b : Bool) :
    pinWeight J G S τ g (Function.update σ i b) = Real.exp (g i * spin b) *
      if Agree S σ τ then Real.exp (energy J (G.deleteIncidenceSet i) σ +
        ∑ v ∈ univ.erase i, (g v + spin b * toward J G i v) * spin (σ v)) else 0 := by
  unfold pinWeight
  simp only [agree_update hi]
  split_ifs
  · rw [← Real.exp_add, energy_delete J G i, energy_update,
      ← Finset.add_sum_erase univ (fun v => g v * _) (mem_univ i),
      ← Finset.add_sum_erase univ (fun v => toward J G i v * _) (mem_univ i),
      sum_erase_update, sum_erase_update]
    have h0 : toward J G i i = 0 := by simp [toward]
    simp only [Function.update_self, h0, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    ring_nf
  · simp

theorem two_mul_part_delete {i : V} (hi : i ∉ S) (h : V → ℝ) :
    2 * part J (G.deleteIncidenceSet i) S τ h = 2 * Real.cosh (h i) * cavity J G S τ i h := by
  unfold part cavity
  rw [two_mul_sum_update i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : ∀ v, toward J (G.deleteIncidenceSet i) i v = 0 := fun v => by
    simp [toward, SimpleGraph.deleteIncidenceSet_adj]
  have h1 : (G.deleteIncidenceSet i).deleteIncidenceSet i = G.deleteIncidenceSet i := by
    ext v w; simp only [SimpleGraph.deleteIncidenceSet_adj]; tauto
  rw [pinWeight_update hi, pinWeight_update hi, h1]
  simp only [h0, mul_zero, add_zero]
  rw [← add_mul, Real.cosh_eq]
  congr 1
  simp only [spin]
  norm_num
  ring

/-- The half-log-odds at a free vertex. -/
theorem artanh_smean_eq {i : V} (hi : i ∉ S) (g : V → ℝ) :
    2 * Real.artanh (smean (pinLaw J G S τ g) i) = 2 * g i +
      Real.log (part J (G.deleteIncidenceSet i) S τ fun v => g v + toward J G i v) -
      Real.log (part J (G.deleteIncidenceSet i) S τ fun v => g v - toward J G i v) := by
  set A := Real.exp (g i) * cavity J G S τ i fun v => g v + toward J G i v with hA
  set B := Real.exp (-g i) * cavity J G S τ i fun v => g v - toward J G i v with hB
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (cavity_pos _)
  have hB0 : 0 < B := mul_pos (Real.exp_pos _) (cavity_pos _)
  have h1 : 2 * part J G S τ g = A + B := by
    unfold part
    rw [two_mul_sum_update i, Finset.sum_add_distrib, hA, hB, cavity, cavity, Finset.mul_sum,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun σ _ => ?_ <;> rw [pinWeight_update hi] <;>
      simp [spin, sub_eq_add_neg]
  have h2 : 2 * ∑ σ, pinWeight J G S τ g σ * spin (σ i) = A - B := by
    rw [two_mul_sum_update i, Finset.sum_add_distrib, hA, hB, cavity, cavity, Finset.mul_sum,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun σ _ => ?_ <;> rw [pinWeight_update hi] <;>
      simp [spin, sub_eq_add_neg]
  have hm : smean (pinLaw J G S τ g) i = (A - B) / (A + B) := by
    rw [smean_pinLaw, ← h1, ← h2, mul_div_mul_left _ _ two_ne_zero]
  have hAB : 0 < A + B := by positivity
  have h0 : toward J G i i = 0 := by simp [toward]
  have key : ∀ h : V → ℝ, Real.log (part J (G.deleteIncidenceSet i) S τ h) =
      Real.log (Real.cosh (h i)) + Real.log (cavity J G S τ i h) := fun h => by
    rw [← Real.log_mul (Real.cosh_pos _).ne' (cavity_pos _).ne']
    congr 1
    linarith [two_mul_part_delete (J := J) (G := G) (τ := τ) hi h]
  have e1 : (1 + (A - B) / (A + B)) / (1 - (A - B) / (A + B)) = A / B := by
    have e2 : 1 + (A - B) / (A + B) = 2 * A / (A + B) := by field_simp; ring
    have e3 : 1 - (A - B) / (A + B) = 2 * B / (A + B) := by field_simp; ring
    rw [e2, e3]; field_simp
  rw [hm, Real.artanh_eq_half_log ⟨by rw [le_div_iff₀ hAB]; linarith,
    by rw [div_le_iff₀ hAB]; linarith⟩, e1, Real.log_div hA0.ne' hB0.ne', hA, hB,
    Real.log_mul (Real.exp_pos _).ne' (cavity_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (cavity_pos _).ne', Real.log_exp, Real.log_exp, key, key, h0]
  simp only [add_zero, sub_zero]
  ring

/-! ### Switching the neighbours one at a time -/

/-- The fields after the first `k` neighbours have been switched. -/
def midField (J : Sym2 V → ℝ) (i : V) (l : List V) (k : ℕ) (g : V → ℝ) : V → ℝ := fun v =>
  g v + (if v ∈ l.take k then J s(i, v) else 0) - (if v ∈ l.drop k then J s(i, v) else 0)

theorem switch_aux {l : List V} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) (v : V) :
    (v ∈ l.take (k + 1) ↔ v ∈ l.take k ∨ v = l[k]) ∧
    (v ∈ l.drop k ↔ v = l[k] ∨ v ∈ l.drop (k + 1)) ∧
    l[k] ∉ l.take k ∧ l[k] ∉ l.drop (k + 1) := by
  refine ⟨by rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton],
    by rw [List.drop_eq_getElem_cons hk, List.mem_cons], ?_, ?_⟩
  · intro h
    have h1 := List.disjoint_take_drop hl le_rfl h
    rw [List.drop_eq_getElem_cons hk] at h1
    exact h1 List.mem_cons_self
  · have h1 := hl.sublist (List.drop_sublist k l)
    rw [List.drop_eq_getElem_cons hk, List.nodup_cons] at h1
    exact h1.1

theorem midField_succ (J : Sym2 V → ℝ) (i : V) {l : List V} (hl : l.Nodup) {k : ℕ}
    (hk : k < l.length) (g : V → ℝ) : midField J i l (k + 1) g =
      fun v => switchField J i l k g v + if v = l[k] then J s(i, l[k]) else 0 := by
  funext v
  obtain ⟨h1, -, h3, h4⟩ := switch_aux hl hk v
  unfold midField switchField
  by_cases h : v = l[k]
  · subst h; simp [h1, h3, h4]
  · simp [h1, h]

theorem midField_self (J : Sym2 V → ℝ) (i : V) {l : List V} (hl : l.Nodup) {k : ℕ}
    (hk : k < l.length) (g : V → ℝ) : midField J i l k g =
      fun v => switchField J i l k g v + if v = l[k] then -J s(i, l[k]) else 0 := by
  funext v
  obtain ⟨-, h2, h3, h4⟩ := switch_aux hl hk v
  unfold midField switchField
  by_cases h : v = l[k]
  · subst h; simp [h2, h3, h4]; ring
  · simp [h2, h]

/-- **The marginal recursion (3.1).** -/
theorem marginalRecursion : MarginalRecursion := by
  intro V _ _ J G S τ g i hi l hl hadj
  have e1 : (fun v => g v + toward J G i v) = midField J i l l.length g := by
    funext v; simp [midField, toward, hadj]
  have e0 : (fun v => g v - toward J G i v) = midField J i l 0 g := by
    funext v; simp [midField, toward, hadj]
  have h := artanh_smean_eq (J := J) (G := G) (τ := τ) hi g
  rw [e1, e0] at h
  have h2 : ∑ k : Fin l.length, 2 * Real.artanh (Real.tanh (J s(i, l[k])) *
      smean (pinLaw J (G.deleteIncidenceSet i) S τ (switchField J i l k g)) l[k]) =
      Real.log (part J (G.deleteIncidenceSet i) S τ (midField J i l l.length g)) -
        Real.log (part J (G.deleteIncidenceSet i) S τ (midField J i l 0 g)) := by
    rw [← Finset.sum_range_sub
      (fun k => Real.log (part J (G.deleteIncidenceSet i) S τ (midField J i l k g))) l.length,
      ← Fin.sum_univ_eq_sum_range (fun k =>
        Real.log (part J (G.deleteIncidenceSet i) S τ (midField J i l (k + 1) g)) -
        Real.log (part J (G.deleteIncidenceSet i) S τ (midField J i l k g))) l.length]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [midField_succ J i hl k.2, midField_self J i hl k.2, log_part_switch]
    rfl
  rw [← Finset.mul_sum] at h2
  linarith

end CriticalMixing.IsingUpper
