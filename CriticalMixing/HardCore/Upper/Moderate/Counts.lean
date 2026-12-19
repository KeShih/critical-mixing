import CriticalMixing.HardCore.Upper.Moderate.Red
import CriticalMixing.HardCore.Upper.Influence.Scales
import CriticalMixing.Shared.Moment

/-!
# The size of the scores, and the column bound

A walk to the query of a candidate, followed by the path to the candidate, is a simple path. So the
weights are bounded by `Shared.pathTail`, and the columns by the number of simple paths with a given end.
The sum of `qual` over all sites is exact, because the candidate sets along a walk are disjoint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Moderate

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ρ₀ : V → Ord V} {d : ℕ}
  {t : ℝ} {lam : V → ℝ}

/-! ## Composition of walks -/

lemma pavg_add (L n : ℕ) (Q : St V) (φ : St V → ℝ) :
    pavg G ρ₀ d (L + n) Q (fun p => φ (run G ρ₀ Q p)) =
      pavg G ρ₀ d L Q fun p => pavg G ρ₀ d n (run G ρ₀ Q p) fun q => φ (run G ρ₀ (run G ρ₀ Q p) q) := by
  induction L generalizing Q with
  | zero => rw [pavg_zero, Nat.zero_add]; rfl
  | succ L ih =>
    rw [Nat.add_right_comm, pavg_succ, pavg_succ]
    simp only [run_cons, ih]

/-! ## The weight of one site -/

/-- The walks to the query of a candidate extend to simple paths to the candidate. -/
lemma card_hit_le (F : Finset V) (j : ℕ) (Q : St V) (z : V) :
    ((SW G ρ₀ j Q).filter fun p => z ∈ cand G d t F (run G ρ₀ Q p)).card ≤
      (Shared.simplePaths G Q.2 z (j + RB d t)).card := by
  refine (Finset.card_le_card (t := (Shared.simplePaths G Q.2 z (j + RB d t)).image
    fun l => (l.take (j + 1)).tail) fun p hp => ?_).trans Finset.card_image_le
  obtain ⟨hp, hz⟩ := Finset.mem_filter.1 hp
  simp only [cand, mem_filter, mem_univ, true_and] at hz
  obtain ⟨l, hl, hd⟩ := hz
  obtain ⟨l', h1, h2, -⟩ := append_path hp hl fun w hw => (hd w hw).1
  exact Finset.mem_image.2 ⟨l', h1, by rw [h2]; rfl⟩

lemma pavg_hit_le (F : Finset V) (j : ℕ) (Q : St V) (z : V) :
    pavg G ρ₀ d j Q (fun p => if z ∈ cand G d t F (run G ρ₀ Q p) then 1 else 0) ≤
      ((Shared.simplePaths G Q.2 z (j + RB d t)).card : ℝ) / (d : ℝ) ^ j := by
  unfold pavg
  rw [Finset.sum_boole]
  have : (((SW G ρ₀ j Q).filter fun p => z ∈ cand G d t F (run G ρ₀ Q p)).card : ℝ) ≤
      (Shared.simplePaths G Q.2 z (j + RB d t)).card := by exact_mod_cast card_hit_le F j Q z
  gcongr

/-- Split the qualifying walks according to the position of the candidate. -/
lemma qual_le_sum (hG : ∀ v, G.degree v ≤ d + 1) {ε : ℝ} {F : Finset V} {Q : St V}
    (hQ : Nontop G Q) (z : V) : qual G ρ₀ d t lam ε F Q z ≤ ∑ j ∈ Ico (jB t) (mB t),
      pavg G ρ₀ d j Q fun p => if z ∈ cand G d t F (run G ρ₀ Q p) then 1 else 0 := by
  refine le_trans (pavg_mono (ψ := fun p => ∑ j ∈ Ico (jB t) (mB t),
    if z ∈ cand G d t F (run G ρ₀ Q (p.take j)) then 1 else 0) fun p hp => ?_) ?_
  · split_ifs with h
    · obtain ⟨-, i, hi, hj, hz⟩ := h
      rw [length_of_mem hp] at hi
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
        if z ∈ cand G d t F (run G ρ₀ Q (p.take j)) then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_Ico.2 ⟨by omega, hi⟩))
      rw [ite_eq_left hz]
    · exact Finset.sum_nonneg fun _ _ => by positivity
  · rw [pavg_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    exact pavg_take hG (Finset.mem_Ico.1 hj).2.le hQ
      (φ := fun p => if z ∈ cand G d t F (run G ρ₀ Q p) then 1 else 0) fun _ => by positivity

/-- **The bound (8.7) before scaling.** -/
lemma qual_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hj : 1 ≤ jB t) {ε : ℝ} {F : Finset V}
    {Q : St V} (hQ : Nontop G Q) (z : V) :
    qual G ρ₀ d t lam ε F Q z ≤ (d : ℝ) ^ RB d t * (28 / jB t) := by
  have hd0 : (0 : ℝ) < d := by positivity
  refine (qual_le_sum hG hQ z).trans ?_
  refine le_trans (Finset.sum_le_sum fun j _ => pavg_hit_le F j Q z) ?_
  have e : ∀ j, ((Shared.simplePaths G Q.2 z (j + RB d t)).card : ℝ) / (d : ℝ) ^ j =
      (d : ℝ) ^ RB d t * (((Shared.simplePaths G Q.2 z (j + RB d t)).card : ℝ) /
        (d : ℝ) ^ (j + RB d t)) := fun j => by
    rw [pow_add]; field_simp
  simp only [e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (Shared.pathTail hd hG Q.2 z hj (mB t + RB d t))
  rw [Finset.sum_Ico_add' (fun i => ((Shared.simplePaths G Q.2 z i).card : ℝ) / (d : ℝ) ^ i)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity
  rw [Finset.mem_Ico] at hi
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

/-! ## The sum over the sites -/

/-- A regular walk has `d ^ R` candidates at each tested position, all distinct. -/
lemma card_hits (hsz : Sz G d t) {ε : ℝ} (hε : ε ≤ 2 * del t ^ 220) {F : Finset V} {Q : St V}
    (hQ : Nontop G Q) {p : List V} (hp : p ∈ SW G ρ₀ (mB t) Q) (hT : Tst G ρ₀ d t lam ε F 0 Q p) :
    (univ.filter fun z => Hit G ρ₀ d t F 0 Q p z).card = (mB t - jB t) * d ^ RB d t := by
  have hlen := length_of_mem hp
  have hreg : ∀ i ∈ Ico (jB t) (mB t), Regular G d t lam F (run G ρ₀ Q (p.take i)) := fun i hi => by
    rw [Finset.mem_Ico] at hi
    exact hsz.regular (nontop_run hQ hp i)
      ((hT i (by omega) (by omega)).mono (Finset.Subset.refl _) hε)
  have e : (univ.filter fun z => Hit G ρ₀ d t F 0 Q p z) =
      (Ico (jB t) (mB t)).biUnion fun i => cand G d t F (run G ρ₀ Q (p.take i)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Hit, mem_Ico, hlen, zero_add]
    exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨i, ⟨h2, h1⟩, h3⟩, fun ⟨i, ⟨h2, h1⟩, h3⟩ => ⟨i, h1, h2, h3⟩⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl fun i hi => (hreg i hi).card_cand]
  · simp
  · intro i hi j hj hij
    have hi' := Finset.mem_Ico.1 hi
    have hj' := Finset.mem_Ico.1 hj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact (hreg j hj).cand_disjoint (mem_run_of_take h (by omega))
    · exact ((hreg i hi).cand_disjoint (mem_run_of_take h (by omega))).symm

/-- The sum of `qual` over all sites. -/
lemma sum_qual (hsz : Sz G d t) {ε : ℝ} (hε : ε ≤ 2 * del t ^ 220) {F : Finset V} {Q : St V}
    (hQ : Nontop G Q) : ∑ z, qual G ρ₀ d t lam ε F Q z =
      ((mB t - jB t : ℕ) : ℝ) * (d : ℝ) ^ RB d t *
        pavg G ρ₀ d (mB t) Q fun p => if Tst G ρ₀ d t lam ε F 0 Q p then 1 else 0 := by
  unfold qual
  rw [← pavg_sum, ← pavg_mul]
  refine pavg_congr fun p hp => ?_
  by_cases hT : Tst G ρ₀ d t lam ε F 0 Q p
  · simp only [hT, true_and, ite_true, mul_one, Finset.sum_boole]
    rw [card_hits hsz hε hQ hp hT]
    push_cast; ring
  · simp [hT]

lemma sum_qual_le (hsz : Sz G d t) {ε : ℝ} (hε : ε ≤ 2 * del t ^ 220) {F : Finset V} {Q : St V}
    (hQ : Nontop G Q) : ∑ z, qual G ρ₀ d t lam ε F Q z ≤ mB t * (d : ℝ) ^ RB d t := by
  rw [sum_qual hsz hε hQ]
  have h1 : pavg G ρ₀ d (mB t) Q (fun p => if Tst G ρ₀ d t lam ε F 0 Q p then 1 else 0) ≤ 1 :=
    pavg_le_of_le hsz.degree_le hQ zero_le_one fun _ _ => by split_ifs <;> norm_num
  have h2 : ((mB t - jB t : ℕ) : ℝ) ≤ mB t := by exact_mod_cast Nat.sub_le _ _
  have h3 : 0 ≤ pavg G ρ₀ d (mB t) Q (fun p => if Tst G ρ₀ d t lam ε F 0 Q p then 1 else 0) :=
    pavg_nonneg fun _ _ => by split_ifs <;> norm_num
  calc _ ≤ (mB t : ℝ) * (d : ℝ) ^ RB d t * 1 := by gcongr
    _ = _ := mul_one _

/-! ## The scores `w_s` -/

lemma wS_mul (hd : 2 ≤ d) (s : Bool) :
    wS d t s * (d : ℝ) ^ RB d t = (1 - del t) * aa d ^ 2 * if s then (d : ℝ) else 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold wS
  rw [div_mul_cancel₀ _ (by positivity)]
  cases s <;> simp

lemma wS_true_le (hd : 2 ≤ d) (h0 : 0 ≤ del t) (_h1 : del t ≤ 1) :
    wS d t true * (d : ℝ) ^ RB d t ≤ 9 / 4 * d := by
  rw [wS_mul hd, ite_eq_left rfl]
  have ha := aa_le hd
  have ha' := one_le_aa hd
  have h2 : aa d ^ 2 ≤ 9 / 4 := by nlinarith
  calc (1 - del t) * aa d ^ 2 * (d : ℝ) ≤ 1 * (9 / 4) * d := by
        gcongr
        linarith
    _ = _ := by ring

lemma wS_le (hd : 2 ≤ d) (_h0 : 0 ≤ del t) (h1 : del t ≤ 1) (s : Bool) : wS d t s ≤ wS d t true := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h2 := wS_mul (t := t) hd s
  have h3 := wS_mul (t := t) hd true
  have h4 : 0 ≤ (1 - del t) * aa d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h5 : wS d t s * (d : ℝ) ^ RB d t ≤ wS d t true * (d : ℝ) ^ RB d t := by
    rw [h2, h3]
    refine mul_le_mul_of_nonneg_left ?_ h4
    cases s <;> simp [hd1]
  exact le_of_mul_le_mul_right h5 (by positivity)

lemma wS_diff (hd : 2 ≤ d) (h0 : 0 ≤ del t) (h1 : del t ≤ 1) : 0 ≤ wS d t true - wS d t false ∧
    (wS d t true - wS d t false) * (d : ℝ) ^ RB d t ≤ 9 / 4 * d := by
  refine ⟨by linarith [wS_le hd h0 h1 false], ?_⟩
  have h2 := wS_true_le (t := t) hd h0 h1
  have h3 := mul_nonneg (wS_nonneg (d := d) h0 h1 false) (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ RB d t)
  linarith

/-! ## The scores and the coefficients -/

lemma score_nonneg (h0 : 0 ≤ del t) (h1 : del t ≤ 1) (Q : St V) (Y : Rec V) (z : V) :
    0 ≤ score G ρ₀ d t lam Q Y z := by
  unfold score
  split_ifs
  · exact mul_nonneg (wS_nonneg h0 h1 _) qual_nonneg
  · exact le_rfl

lemma score_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ del t) (h1 : del t ≤ 1)
    (hj : 1 ≤ jB t) (Q : St V) (Y : Rec V) (z : V) :
    score G ρ₀ d t lam Q Y z ≤ 63 * d / jB t := by
  unfold score
  split_ifs with hQ
  · calc _ ≤ wS d t true * ((d : ℝ) ^ RB d t * (28 / jB t)) :=
          mul_le_mul (wS_le hd h0 h1 _) (qual_le hd hG hj hQ z) qual_nonneg (wS_nonneg h0 h1 _)
      _ = wS d t true * (d : ℝ) ^ RB d t * (28 / jB t) := by ring
      _ ≤ 9 / 4 * d * (28 / jB t) := by
          refine mul_le_mul_of_nonneg_right (wS_true_le hd h0 h1) (by positivity)
      _ = _ := by ring
  · positivity

lemma coef_nonneg (hd : 2 ≤ d) (h0 : 0 ≤ del t) (h1 : del t ≤ 1) (Y : Rec V) (Q : St V) (z : V) :
    0 ≤ coef G ρ₀ d t lam Y Q z := by
  unfold coef
  split_ifs
  · exact mul_nonneg qual_nonneg (div_nonneg (wS_diff hd h0 h1).1 (Nat.cast_nonneg _))
  · exact le_rfl

lemma coef_le (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (h0 : 0 ≤ del t) (h1 : del t ≤ 1)
    (hj : 1 ≤ jB t) (Y : Rec V) (Q : St V) (z : V) :
    coef G ρ₀ d t lam Y Q z ≤ 63 * d / (jB t * mB t) := by
  obtain ⟨h2, h3⟩ := wS_diff (t := t) hd h0 h1
  unfold coef
  split_ifs with hQ
  · calc _ ≤ (d : ℝ) ^ RB d t * (28 / jB t) * ((wS d t true - wS d t false) / mB t) :=
          mul_le_mul_of_nonneg_right (qual_le hd hG hj hQ z) (div_nonneg h2 (Nat.cast_nonneg _))
      _ = (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * (28 / jB t / mB t) := by ring
      _ ≤ 9 / 4 * d * (28 / jB t / mB t) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [div_div]; ring
  · positivity

lemma coef_sum (hsz : Sz G d t) (hm : 0 < mB t) (Y : Rec V) (Q : St V) :
    ∑ z, coef G ρ₀ d t lam Y Q z ≤ 9 / 4 * d := by
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  obtain ⟨h2, h3⟩ := wS_diff (t := t) hsz.two_le h0 h1
  have hm' : (0 : ℝ) < mB t := by exact_mod_cast hm
  unfold coef
  split_ifs with hQ
  · rw [← Finset.sum_mul]
    have h4 : (0 : ℝ) ≤ del t ^ 220 := by positivity
    calc _ ≤ mB t * (d : ℝ) ^ RB d t * ((wS d t true - wS d t false) / mB t) :=
          mul_le_mul_of_nonneg_right (sum_qual_le hsz (by linarith) hQ)
            (div_nonneg h2 (Nat.cast_nonneg _))
      _ = (wS d t true - wS d t false) * (d : ℝ) ^ RB d t := by field_simp
      _ ≤ _ := h3
  · simp only [Finset.sum_const_zero]; positivity

/-! ## Columns -/

/-- The walks of one prescribed prefix length contribute at most `4 d` to a column. -/
lemma column_one (hsz : Sz G d t) (hm : 0 < mB t) (Y : Rec V) {L : ℕ} (hL : 1 ≤ L) (z : V) :
    ∑ i, (sw G d (detOrd ρ₀))^[L] (fun Q => coef G ρ₀ d t lam Y Q z) (∅, i) ≤ 4 * d := by
  have hd := hsz.two_le
  have hd0 : (0 : ℝ) < d := by positivity
  have h0 := hsz.del_pos.le
  have h1 : del t ≤ 1 := by linarith [hsz.del_le]
  obtain ⟨h2, h3⟩ := wS_diff (t := t) hd h0 h1
  have hm' : (0 : ℝ) < mB t := by exact_mod_cast hm
  set F := Fr G lam (rt t) Y with hF
  set w := (wS d t true - wS d t false) / mB t with hw
  have hw0 : 0 ≤ w := div_nonneg h2 hm'.le
  have step : ∀ i : V, (sw G d (detOrd ρ₀))^[L] (fun Q => coef G ρ₀ d t lam Y Q z) (∅, i) ≤
      ∑ j ∈ Ico (jB t) (mB t), w * (((Shared.simplePaths G i z (L + j + RB d t)).card : ℝ) /
        (d : ℝ) ^ (L + j)) := by
    intro i
    rw [sw_iterate]
    refine le_trans (pavg_mono (ψ := fun p => ∑ j ∈ Ico (jB t) (mB t), w *
      pavg G ρ₀ d j (run G ρ₀ (∅, i) p) fun q =>
        if z ∈ cand G d t F (run G ρ₀ (run G ρ₀ (∅, i) p) q) then 1 else 0) fun p _ => ?_) ?_
    · rw [← Finset.mul_sum]
      unfold coef
      split_ifs with hQ
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (qual_le_sum hsz.degree_le hQ z) hw0
      · exact mul_nonneg hw0 (Finset.sum_nonneg fun _ _ => pavg_nonneg fun _ _ => by positivity)
    · rw [pavg_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [pavg_mul]
      refine mul_le_mul_of_nonneg_left ?_ hw0
      rw [← pavg_add L j (∅, i) fun Q => if z ∈ cand G d t F Q then (1 : ℝ) else 0]
      exact pavg_hit_le F (L + j) (∅, i) z
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Finset.sum_comm]
  have hlev : ∀ j ∈ Ico (jB t) (mB t), ∑ i, w * (((Shared.simplePaths G i z (L + j + RB d t)).card : ℝ) /
      (d : ℝ) ^ (L + j)) ≤ w * ((d : ℝ) ^ RB d t * (3 / 2)) := by
    intro j _
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hw0
    have e : ∀ i, ((Shared.simplePaths G i z (L + j + RB d t)).card : ℝ) / (d : ℝ) ^ (L + j) =
        (d : ℝ) ^ RB d t * (((Shared.simplePaths G z i (L + j + RB d t)).card : ℝ) /
          (d : ℝ) ^ (L + j + RB d t)) := fun i => by
      rw [Shared.card_simplePaths_comm G i z, pow_add _ (L + j)]; field_simp
    simp only [e, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Shared.sum_pathWeight_level_le (by omega) hsz.degree_le z (by omega)).trans (aa_le hd)
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have h5 : ((mB t - jB t : ℕ) : ℝ) ≤ mB t := by exact_mod_cast Nat.sub_le _ _
  calc ((mB t - jB t : ℕ) : ℝ) * (w * ((d : ℝ) ^ RB d t * (3 / 2)))
      ≤ mB t * (w * ((d : ℝ) ^ RB d t * (3 / 2))) := by gcongr
    _ = (wS d t true - wS d t false) * (d : ℝ) ^ RB d t * (3 / 2) := by rw [hw]; field_simp
    _ ≤ 9 / 4 * d * (3 / 2) := by gcongr
    _ ≤ 4 * d := by linarith

/-- **The column bound (7.5).** -/
lemma column (hsz : Sz G d t) (hm : 0 < mB t) (Y : Rec V) (z : V) :
    ∑ i, prefSum G d (detOrd ρ₀) t (fun Q => coef G ρ₀ d t lam Y Q z) i ≤
      4 * d * (lB t * JB t) := by
  unfold prefSum
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _l ∈ Icc 1 (lB t), (JB t : ℝ) * (4 * d) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.sum_comm]
        refine (Finset.sum_le_sum fun j _ => column_one hsz hm Y (L := l + j * hB t)
          (by have := (Finset.mem_Icc.1 hl).1; omega) z).trans ?_
        simp
    _ = _ := by simp; ring

end CriticalMixing.HardCoreUpper.Moderate
