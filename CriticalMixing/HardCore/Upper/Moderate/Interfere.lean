import CriticalMixing.HardCore.Upper.Moderate.Counts
import CriticalMixing.HardCore.Upper.Rounds.Coins

/-!
# Interference between blue observations

The coins of the second round are a random subset `B` of `A` of density `θ`. For a site `z` the free set
that is used in its score is that of the record with `B.erase z`. `miss_walk` bounds the probability that
a walk which qualifies for `z` in the first free set does not qualify after the second round.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset CriticalMixing.HardCoreUpper.Rounds
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t r θ : ℝ} {lam : V → ℝ} {X : V → Bool} {S E A : Finset V}

/-! ## Coins -/

/-- The coin of `z` is independent of the others. -/
lemma avg_erase {z : V} (hz : z ∈ A) (u : ℝ) (g : Finset V → ℝ) :
    avg u A (fun B => if z ∈ B then g (B.erase z) else 0) = u * avg u A fun B => g (B.erase z) := by
  obtain ⟨A', hA, rfl⟩ : ∃ A', z ∉ A' ∧ A = insert z A' :=
    ⟨A.erase z, Finset.notMem_erase z A, (Finset.insert_erase hz).symm⟩
  rw [avg_insert hA, avg_insert hA, ← avg_mul]
  refine avg_congr fun B hB => ?_
  have h : z ∉ B := fun h => hA (hB h)
  rw [ite_eq_left (Finset.mem_insert_self z B), ite_eq_right h, Finset.erase_insert h,
    Finset.erase_eq_of_notMem h]
  ring

lemma avg_mem_le (h0 : 0 ≤ θ) (v : V) : avg θ A (fun B => if v ∈ B then 1 else 0) ≤ θ := by
  have h := avg_linear θ A fun w => if w = v then 1 else 0
  simp only [Finset.sum_ite_eq'] at h
  rw [h]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact h0

lemma avg_pavg (n : ℕ) (Q : St V) (φ : Finset V → List V → ℝ) :
    avg θ A (fun B => pavg G ρ₀ d n Q (φ B)) = pavg G ρ₀ d n Q fun p => avg θ A fun B => φ B p := by
  simp only [avg, pavg, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  ring

/-! ## Missing vertices -/

/-- A vertex is lost through itself or through a neighbour. -/
lemma miss_vertex {B : Finset V} {v : V} (hv : v ∈ Fr G lam r (obs X S E))
    (h : v ∉ Fr G lam r (obs X (S ∪ B) E)) : v ∈ B ∨ ∃ u ∈ G.neighborFinset v, u ∈ B := by
  rw [mem_Fr_obs] at hv h
  obtain ⟨h1, h2, h3, h4⟩ := hv
  by_contra hcon
  push Not at hcon
  refine h ⟨h1, fun h' => (Finset.mem_union.1 h').elim h2 hcon.1, h3, fun u hu hXu hadj => ?_⟩
  have huB : u ∉ B := hcon.2 u (by simpa using hadj.symm)
  refine h4 u (hu.imp_left fun h' => (Finset.mem_union.1 h').resolve_right huB) hXu hadj

/-- The indicator that `v` is lost when the coins other than that of `z` are used. -/
def miss (G : SimpleGraph V) (lam : V → ℝ) (r : ℝ) (X : V → Bool) (S E : Finset V) (z v : V)
    (B : Finset V) : ℝ :=
  if v ∈ Fr G lam r (obs X S E) ∧ v ∉ Fr G lam r (obs X (S ∪ B.erase z) E) then 1 else 0

lemma miss_nonneg (z v : V) (B : Finset V) : 0 ≤ miss G lam r X S E z v B := by
  unfold miss; split_ifs <;> norm_num

lemma miss_avg (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (z v : V) :
    avg θ A (miss G lam r X S E z v) ≤ (d + 2) * θ := by
  have h2 : ∀ B ⊆ A, miss G lam r X S E z v B ≤
      (if v ∈ B then 1 else 0) + ∑ u ∈ G.neighborFinset v, if u ∈ B then (1 : ℝ) else 0 := by
    intro B _
    have hs : 0 ≤ ∑ u ∈ G.neighborFinset v, if u ∈ B then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    unfold miss
    split_ifs with h3 h4 h4
    · linarith
    · rcases miss_vertex h3.1 h3.2 with h5 | ⟨u, hu, h5⟩
      · exact absurd (Finset.mem_of_mem_erase h5) h4
      · rw [zero_add]
        refine le_trans ?_ (Finset.single_le_sum (f := fun u => if u ∈ B then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hu)
        simp only [ite_eq_left (Finset.mem_of_mem_erase h5), le_refl]
    · linarith
    · linarith
  refine (avg_mono h0 h1 h2).trans ?_
  rw [avg_add, avg_sum]
  have h3 := Finset.sum_le_sum fun u (_ : u ∈ G.neighborFinset v) => avg_mem_le (A := A) h0 u
  rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at h3
  have h4 : (G.degree v : ℝ) ≤ d + 1 := by exact_mod_cast hG v
  have h5 := avg_mem_le (A := A) h0 v
  nlinarith

/-! ## Loss of regularity -/

lemma regMass_le_one (hsz : Sz G d t) {F : Finset V} {Q : St V} (hQ : Nontop G Q) :
    regMass G d t lam F Q ≤ 1 := by
  rw [regMass_eq_mass hsz.two_le hsz.degree_le hQ]
  exact Env.mass_le_one (testEnv_ok hsz.two_le hsz.degree_le hQ) _ _

/-- The local path `l` is successful. -/
def LocOK (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V)
    (l : List V) : Prop :=
  Shared.IsInduced G l ∧ ∀ w ∈ l, w ∉ Q.1 ∧ w ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam w

lemma regMass_eq_sum (F : Finset V) (Q : St V) : regMass G d t lam F Q =
    ∑ z, ∑ l ∈ Shared.simplePaths G Q.2 z (KB t),
      (if LocOK G d t lam F Q l then 1 else 0) / (d : ℝ) ^ KB t := by
  unfold regMass
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_div, Finset.sum_boole]
  congr 2
  refine congrArg Finset.card ?_
  ext l
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

/-- The mean decrease of the success probability of a local test. -/
lemma reg_drop (hsz : Sz G d t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Q : St V} (hQ : Nontop G Q) (z : V) :
    avg θ A (fun B => regMass G d t lam (Fr G lam r (obs X S E)) Q -
      regMass G d t lam (Fr G lam r (obs X (S ∪ B.erase z) E)) Q) ≤ (KB t + 1) * ((d + 2) * θ) := by
  set F := Fr G lam r (obs X S E) with hF
  have hpt : ∀ B ⊆ A, regMass G d t lam F Q -
      regMass G d t lam (Fr G lam r (obs X (S ∪ B.erase z) E)) Q ≤
      ∑ z', ∑ l ∈ Shared.simplePaths G Q.2 z' (KB t),
        (if LocOK G d t lam F Q l then 1 else 0) / (d : ℝ) ^ KB t *
          ∑ w ∈ l.toFinset, miss G lam r X S E z w B := by
    intro B _
    rw [regMass_eq_sum, regMass_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun z' _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hm : 0 ≤ ∑ w ∈ l.toFinset, miss G lam r X S E z w B :=
      Finset.sum_nonneg fun w _ => miss_nonneg z w B
    rw [← sub_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases h2 : LocOK G d t lam F Q l
    · rw [ite_eq_left h2, one_mul]
      split_ifs with h3
      · rw [sub_self]; exact hm
      · rw [sub_zero]
        obtain ⟨w, hw, h4⟩ : ∃ w ∈ l, w ∉ Fr G lam r (obs X (S ∪ B.erase z) E) := by
          by_contra hcon
          push Not at hcon
          exact h3 ⟨h2.1, fun w hw => ⟨(h2.2 w hw).1, hcon w hw, (h2.2 w hw).2.2⟩⟩
        refine le_trans ?_ (Finset.single_le_sum (fun w _ => miss_nonneg z w B)
          (List.mem_toFinset.2 hw))
        rw [miss, ite_eq_left ⟨(h2.2 w hw).2.1, h4⟩]
    · rw [ite_eq_right h2, zero_mul]
      split_ifs <;> norm_num
  refine (avg_mono h0 h1 hpt).trans ?_
  rw [avg_sum]
  have hC : 0 ≤ (KB t + 1 : ℝ) * ((d + 2) * θ) := by positivity
  calc _ ≤ ∑ z', ∑ l ∈ Shared.simplePaths G Q.2 z' (KB t),
        (if LocOK G d t lam F Q l then 1 else 0) / (d : ℝ) ^ KB t *
          ((KB t + 1) * ((d + 2) * θ)) := by
        refine Finset.sum_le_sum fun z' _ => ?_
        rw [avg_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        rw [avg_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [avg_sum]
        refine (Finset.sum_le_sum fun w _ => miss_avg hsz.degree_le h0 h1 z w).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have h3 : (l.toFinset.card : ℝ) ≤ KB t + 1 := by
          have := List.toFinset_card_le l
          rw [(Shared.mem_simplePaths.1 hl).2.2.2.2] at this
          exact_mod_cast this
        gcongr
    _ = regMass G d t lam F Q * ((KB t + 1) * ((d + 2) * θ)) := by
        rw [regMass_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z' _ => by rw [Finset.sum_mul]
    _ ≤ 1 * ((KB t + 1) * ((d + 2) * θ)) := by
        gcongr; exact regMass_le_one hsz hQ
    _ = _ := one_mul _

/-- Markov's inequality for the decrease. -/
lemma reg_lost (hsz : Sz G d t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Q : St V} (hQ : Nontop G Q) (z : V) :
    avg θ A (fun B => if Reg G d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q ∧
      ¬Reg G d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B.erase z) E)) Q then 1 else 0) ≤
      (KB t + 1) * ((d + 2) * θ) / del t ^ 220 := by
  have hε : 0 < del t ^ 220 := pow_pos hsz.del_pos _
  rw [le_div_iff₀ hε, mul_comm, ← avg_mul]
  refine le_trans (avg_mono h0 h1 fun B _ => ?_)
    (reg_drop (lam := lam) (r := r) (X := X) (S := S) (E := E) (A := A) hsz h0 h1 hQ z)
  have hmono := regMass_mono (G := G) (d := d) (t := t) (lam := lam)
    (Fr_anti (G := G) (lam := lam) (r := r) (X := X) (E := E)
      (Finset.subset_union_left (s₁ := S) (s₂ := B.erase z))) Q
  split_ifs with h2
  · obtain ⟨h3, h4⟩ := h2
    unfold Reg at h3 h4
    linarith
  · linarith

/-! ## Loss of a walk -/

/-- The bound for the probability that a qualifying walk is lost. -/
def eta (d : ℕ) (t θ : ℝ) : ℝ := mB t * ((KB t + 1) * ((d + 2) * θ) / del t ^ 220)

lemma eta_nonneg (hsz : Sz G d t) (h0 : 0 ≤ θ) : 0 ≤ eta d t θ := by
  have := hsz.del_pos
  unfold eta; positivity

/-- The walk qualifies for `z` in the free set `F`. -/
abbrev Ok (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (ε : ℝ) (F : Finset V)
    (Q : St V) (z : V) (p : List V) : Prop :=
  Tst G ρ₀ d t lam ε F 0 Q p ∧ Hit G ρ₀ d t F 0 Q p z

lemma miss_walk (hsz : Sz G d t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Q : St V} (hQ : Nontop G Q) (z : V)
    {p : List V} (hp : p ∈ SW G ρ₀ (mB t) Q)
    (hok : Ok G ρ₀ d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q z p) :
    avg θ A (fun B => if Ok G ρ₀ d t lam (2 * del t ^ 220)
      (Fr G lam r (obs X (S ∪ B.erase z) E)) Q z p then 0 else 1) ≤ eta d t θ := by
  obtain ⟨hT, i₀, hi₀, hj₀, hz⟩ := hok
  have hlen := length_of_mem hp
  have hε : 0 < del t ^ 220 := pow_pos hsz.del_pos _
  refine le_trans (avg_mono (g := fun B => ∑ i ∈ range (mB t),
    if Reg G d t lam (del t ^ 220) (Fr G lam r (obs X S E)) (run G ρ₀ Q (p.take i)) ∧
      ¬Reg G d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B.erase z) E))
        (run G ρ₀ Q (p.take i)) then 1 else 0) h0 h1 fun B _ => ?_) ?_
  · have hs : 0 ≤ ∑ i ∈ range (mB t),
        if Reg G d t lam (del t ^ 220) (Fr G lam r (obs X S E)) (run G ρ₀ Q (p.take i)) ∧
          ¬Reg G d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B.erase z) E))
            (run G ρ₀ Q (p.take i)) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases h2 : Tst G ρ₀ d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B.erase z) E)) 0 Q p
    · have hz' : z ∈ cand G d t (Fr G lam r (obs X (S ∪ B.erase z) E))
          (run G ρ₀ Q (p.take i₀)) := by
        rw [← hsz.cand_eq (nontop_run hQ hp i₀)
          ((hT i₀ hi₀ hj₀).mono (Finset.Subset.refl _) (by linarith)) (h2 i₀ hi₀ hj₀)]
        exact hz
      rw [ite_eq_left ⟨h2, i₀, hi₀, hj₀, hz'⟩]
      exact hs
    · rw [ite_eq_right fun h => h2 h.1]
      unfold Tst at h2
      push Not at h2
      obtain ⟨i, hi, hj, h3⟩ := h2
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num)
        (Finset.mem_range.2 (hlen ▸ hi)))
      rw [ite_eq_left ⟨hT i hi hj, h3⟩]
  · rw [avg_sum]
    refine (Finset.sum_le_sum fun i _ => reg_lost (A := A) hsz h0 h1 (nontop_run hQ hp i) z).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_rfl

/-- The weight of the qualifying walks that are lost. -/
def lost (G : SimpleGraph V) (ρ₀ : V → Ord V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (r : ℝ) (X : V → Bool)
    (S E : Finset V) (Q : St V) (z : V) (B : Finset V) : ℝ :=
  pavg G ρ₀ d (mB t) Q fun p =>
    (if Ok G ρ₀ d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q z p then 1 else 0) *
      if Ok G ρ₀ d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B) E)) Q z p then 0 else 1

lemma lost_nonneg (Q : St V) (z : V) (B : Finset V) : 0 ≤ lost G ρ₀ d t lam r X S E Q z B :=
  pavg_nonneg fun _ _ => by split_ifs <;> norm_num

lemma qual_sub_le (Q : St V) (z : V) (B : Finset V) :
    qual G ρ₀ d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q z ≤
      qual G ρ₀ d t lam (2 * del t ^ 220) (Fr G lam r (obs X (S ∪ B) E)) Q z +
        lost G ρ₀ d t lam r X S E Q z B := by
  simp only [qual, lost, pavg, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
  split_ifs <;> norm_num

lemma avg_lost_le (hsz : Sz G d t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {Q : St V} (hQ : Nontop G Q) (z : V) :
    avg θ A (fun B => lost G ρ₀ d t lam r X S E Q z (B.erase z)) ≤
      eta d t θ * qual G ρ₀ d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q z := by
  unfold lost
  rw [avg_pavg, qual, ← pavg_mul]
  refine pavg_mono fun p hp => ?_
  rw [avg_mul]
  by_cases hok : Ok G ρ₀ d t lam (del t ^ 220) (Fr G lam r (obs X S E)) Q z p
  · rw [ite_eq_left hok, one_mul, mul_one]
    exact miss_walk hsz h0 h1 hQ z hp hok
  · rw [ite_eq_right hok, zero_mul, mul_zero]

end CriticalMixing.HardCoreUpper.Moderate
