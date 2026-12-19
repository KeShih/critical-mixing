import CriticalMixing.HardCore.Upper.Candidates.Stack
import CriticalMixing.HardCore.Upper.Candidates.Params

/-!
# The embedded tree of a regular query, and the counting rule

`testEnv` is the local test behind `regMass`. `Regular` collects the hypotheses on a query whose test
fails with probability at most `2 δ ^ 220`.

* `Regular.safe`: no proposal of at most `8 R + 8` steps can fail.
* `Regular.unique`: labels in the first levels are distinct.
* `Regular.counting`: the failure probability after `j` prescribed steps is at most `2 d ^ j δ ^ 220`.
* `Regular.card_cand`, `Regular.cand_eq_univ`, `Regular.ball`, `Regular.cand_disjoint`: the candidates.
-/

noncomputable section

set_option maxRecDepth 4096

set_option linter.unusedSectionVars false

open Finset CriticalMixing.HardCoreUpper.Candidates
open scoped Classical

namespace CriticalMixing.HardCoreUpper

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Env

variable {E : Env V}

/-- The successful proposals that continue the stack `p` by `n` steps. -/
def ext (E : Env V) : ℕ → List V → Finset (List V)
  | 0, p => if E.Good p then {p} else ∅
  | n + 1, p => (E.slots p).biUnion fun u => ext E n (u :: p)

theorem mem_ext (hE : E.OK) {n : ℕ} {p q : List V} (hp : p ≠ []) :
    q ∈ E.ext n p ↔ E.Good q ∧ p <:+ q ∧ q.length = p.length + n := by
  induction n generalizing p with
  | zero =>
    simp only [ext]
    constructor
    · intro h
      split_ifs at h with hg
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨hg, List.suffix_refl _, rfl⟩
      · simp at h
    · rintro ⟨h1, h2, h3⟩
      have := h2.eq_of_length (by simpa using h3.symm)
      subst this
      simp [h1]
  | succ n ih =>
    simp only [ext, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, -, hq⟩
      obtain ⟨h1, h2, h3⟩ := (ih (by simp)).1 hq
      exact ⟨h1, (List.suffix_cons u p).trans h2, by rw [h3, List.length_cons]; omega⟩
    · rintro ⟨h1, ⟨s, rfl⟩, h3⟩
      have hs : s ≠ [] := by
        rintro rfl
        simp at h3
      obtain ⟨s', u, rfl⟩ : ∃ s' u, s = s' ++ [u] :=
        ⟨s.dropLast, s.getLast hs, (List.dropLast_append_getLast hs).symm⟩
      obtain ⟨v, p', rfl⟩ := List.exists_cons_of_ne_nil hp
      have h4 : (u :: v :: p') <:+ (s' ++ [u]) ++ v :: p' := ⟨s', by simp⟩
      refine ⟨u, (h1.suffix h4 (by simp)).mem_slots hE, (ih (by simp)).2 ⟨h1, h4, ?_⟩⟩
      rw [h3, List.length_cons (a := u)]; omega

theorem card_ext (hE : E.OK) (n : ℕ) {p : List V} (hp : p ≠ []) :
    ((E.ext n p).card : ℝ) = E.mass n p * (E.d : ℝ) ^ n := by
  have hd : (E.d : ℝ) ≠ 0 := by have := hE.two_le; positivity
  induction n generalizing p with
  | zero => simp only [ext, mass]; split_ifs <;> simp
  | succ n ih =>
    rw [ext, Finset.card_biUnion, mass, pow_succ', ← mul_assoc, div_mul_cancel₀ _ hd, Nat.cast_sum,
      Finset.sum_mul]
    · exact Finset.sum_congr rfl fun u _ => ih (by simp)
    · intro _ _ _ _ huv
      refine Finset.disjoint_left.2 fun q h1 h2 => huv ?_
      have e1 := ((mem_ext hE (by simp)).1 h1).2.1
      have e2 := ((mem_ext hE (by simp)).1 h2).2.1
      have := (List.suffix_of_suffix_length_le e1 e2 (by simp)).eq_of_length (by simp)
      exact (List.cons.inj this).1

end Env

/-! ## The local test -/

variable {G : SimpleGraph V} {d : ℕ} {t : ℝ} {lam : V → ℝ} {F : Finset V} {Q : St V}

/-- The local test of a query. -/
def testEnv (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V) : Env V where
  G := G
  d := d
  D w := w ∉ Q.1 ∧ w ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam w
  U := Q.1
  y := Q.2

theorem testEnv_ok (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hQ : Nontop G Q) :
    (testEnv G d t lam F Q).OK :=
  ⟨hd, hG, hQ, fun _u hu h => h.1 hu⟩

/-- The mass in `CandidateLemma` is the success probability of the proposal. -/
theorem regMass_eq_mass (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hQ : Nontop G Q) :
    regMass G d t lam F Q = (testEnv G d t lam F Q).mass (KB t) [Q.2] := by
  set E := testEnv G d t lam F Q with hEdef
  have hE : E.OK := testEnv_ok hd hG hQ
  have hdR : (d : ℝ) ^ KB t ≠ 0 := by have : (0 : ℝ) < d := by positivity
                                      positivity
  have h1 := Env.card_ext hE (KB t) (p := [Q.2]) (by simp)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := E.ext (KB t) [Q.2]) (t := univ)
    (f := fun q => q.headD Q.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  unfold regMass
  rw [← Finset.sum_div, div_eq_iff hdR]
  refine Eq.trans ?_ h1
  rw [h2, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.card_nbij' List.reverse List.reverse ?_ ?_ (fun _ _ => List.reverse_reverse _)
    (fun _ _ => List.reverse_reverse _)
  · intro l hl
    obtain ⟨hl, h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
    obtain ⟨n1, n2, n3, n4, n5⟩ := Shared.mem_simplePaths.1 hl
    have hg : E.Good l.reverse :=
      ⟨(Pth.mk n1 n2 h3 h4).reverse, by rw [List.getLast?_reverse, n3]; rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(Env.mem_ext hE (by simp)).2
      ⟨hg, ?_, by simp [n5]; omega⟩, ?_⟩)
    · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hg.2
      exact ⟨ys, hys.symm⟩
    · simp only [List.headD_eq_head?_getD, List.head?_reverse, n4, Option.getD_some]
  · intro q hq
    obtain ⟨hq, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    obtain ⟨hg, -, h5⟩ := (Env.mem_ext hE (by simp)).1 hq
    have hp := hg.1.reverse
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Shared.mem_simplePaths.2
      ⟨hp.nodup, hp.chain, ?_, ?_, ?_⟩, hp.ind, hp.dom⟩)
    · rw [List.head?_reverse, hg.2]; rfl
    · rw [List.getLast?_reverse]
      cases q with
      | nil => exact absurd rfl hg.ne_nil
      | cons a q => simpa using h3
    · rw [List.length_reverse, h5]; simp [add_comm]

theorem regMass_mono {F' : Finset V} (hF : F ⊆ F') : regMass G d t lam F Q ≤ regMass G d t lam F' Q := by
  unfold regMass
  refine Finset.sum_le_sum fun z _ => ?_
  gcongr with l

/-- A nontop query whose local test fails with probability at most `2 δ ^ 220`. -/
structure Regular (G : SimpleGraph V) (d : ℕ) (t : ℝ) (lam : V → ℝ) (F : Finset V) (Q : St V) :
    Prop where
  two_le : 2 ≤ d
  degree_le : ∀ v, G.degree v ≤ d + 1
  del_pos : 0 < del t
  del_le : del t ≤ 1 / 10
  d_le : (d : ℝ) ≤ (del t)⁻¹ ^ 2
  nontop : Nontop G Q
  reg : 1 - 2 * del t ^ 220 ≤ regMass G d t lam F Q

namespace Regular

variable (h : Regular G d t lam F Q)

include h

theorem ok : (testEnv G d t lam F Q).OK := testEnv_ok h.two_le h.degree_le h.nontop

theorem length_le : 8 * RB d t + 8 ≤ KB t := by
  have := (kB_bounds h.two_le h.del_pos h.del_le h.d_le).1
  omega

theorem defect_root {n : ℕ} (hn : n ≤ KB t) :
    1 - (testEnv G d t lam F Q).mass n [Q.2] ≤ 2 * del t ^ 220 := by
  have h1 := h.reg
  rw [regMass_eq_mass h.two_le h.degree_le h.nontop] at h1
  have := Env.mass_antitone h.ok hn (v := Q.2) (p := [])
  linarith

/-- The counting rule: after `j` prescribed steps of a successful proposal, the probability of a
failure within `n` more steps is at most `2 d ^ j δ ^ 220`. -/
theorem counting {n j : ℕ} {p : List V} (hp : (testEnv G d t lam F Q).Good p)
    (hj : p.length = j + 1) (hn : n + j ≤ KB t) :
    1 - (testEnv G d t lam F Q).mass n p ≤ (d : ℝ) ^ j * (2 * del t ^ 220) :=
  (Env.defect_le h.ok n hp hj).trans
    (mul_le_mul_of_nonneg_left (h.defect_root hn) (pow_nonneg (Nat.cast_nonneg _) _))

/-- No failure can be forced in the first `8 R + 8` steps. -/
theorem safe {n : ℕ} {p : List V} (hp : (testEnv G d t lam F Q).Good p)
    (hn : p.length + n ≤ 8 * RB d t + 9) : (testEnv G d t lam F Q).Safe n p := by
  by_contra hcon
  obtain ⟨v, q, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (by have := h.two_le; omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  simp only [List.length_cons] at hn
  have h1 := Env.mass_le_of_not_safe h.ok n hcon
  have h2 := h.counting (n := n) hp (j := q.length) (by simp) (by have := h.length_le; omega)
  have h3 := tolerance_lt h.two_le h.del_pos h.del_le h.d_le
  have h4 : 1 / (d : ℝ) ^ n ≤ (d : ℝ) ^ q.length * (2 * del t ^ 220) := h1.trans h2
  rw [div_le_iff₀ (by positivity)] at h4
  have h5 : (d : ℝ) ^ (q.length + n) ≤ (d : ℝ) ^ (8 * RB d t + 8) :=
    pow_le_pow_right₀ hdR (by omega)
  have h6 : (0 : ℝ) ≤ 2 * del t ^ 220 := by have := h.del_pos; positivity
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  rw [pow_add] at h7
  linarith

theorem allSafe {n : ℕ} {p : List V} (hp : (testEnv G d t lam F Q).Good p)
    (hn : p.length + n ≤ 8 * RB d t + 9) : (testEnv G d t lam F Q).AllSafe n p := fun q hq hne =>
  h.safe (hp.suffix hq hne) (by have := hq.length_le; omega)

/-- Distinct short proposals reach distinct vertices. -/
theorem unique {p q : List V} (hp : (testEnv G d t lam F Q).Good p)
    (hq : (testEnv G d t lam F Q).Good q) (hn : p.length + q.length ≤ 8 * RB d t + 10)
    (hpq : p.head? = q.head?) : p = q := by
  have hq0 : 0 < q.length := List.length_pos_iff.2 hq.ne_nil
  exact (h.allSafe (n := q.length - 1) hp (by omega)).unique hq (by omega) hpq

theorem good_root : (testEnv G d t lam F Q).Good [Q.2] := by
  by_contra hcon
  have h1 := h.defect_root (Nat.zero_le _)
  rw [Env.mass_eq_zero 0 hcon] at h1
  have : del t ^ 220 ≤ 1 / 10 := by
    calc del t ^ 220 ≤ del t ^ 1 :=
          pow_le_pow_of_le_one h.del_pos.le (by linarith [h.del_le]) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; exact h.del_le
  linarith

/-- The first levels are full: every simple path of `G` from the label that avoids the deleted set is a
successful proposal. -/
theorem good_of_path {p : List V} (h1 : p.Nodup) (h2 : p.IsChain G.Adj) (h3 : p.getLast? = some Q.2)
    (h4 : ∀ w ∈ p, w ∉ Q.1) (hn : p.length ≤ 8 * RB d t + 9) : (testEnv G d t lam F Q).Good p := by
  induction p with
  | nil => simp at h3
  | cons u p ih =>
    cases p with
    | nil =>
      obtain rfl : u = Q.2 := by simpa using h3
      exact h.good_root
    | cons v p =>
      rw [List.isChain_cons_cons] at h2
      have hg := ih (List.nodup_cons.1 h1).2 h2.2 (by simpa using h3)
        (fun w hw => h4 w (List.mem_cons_of_mem _ hw)) (by simp at hn ⊢; omega)
      refine (h.safe (n := 1) hg (by simp at hn ⊢; omega)).2.2 u ?_
      cases p with
      | nil => exact Env.mem_slots_singleton.2 ⟨h2.1.symm, h4 u List.mem_cons_self⟩
      | cons w p =>
        refine Env.mem_slots_cons.2 ⟨?_, h2.1.symm⟩
        rintro rfl
        simp at h1

/-! ### Candidates -/

/-- The candidates are the endpoints of the successful proposals with `R` steps. -/
theorem mem_cand {z : V} : z ∈ cand G d t F Q ↔
    ∃ p, (testEnv G d t lam F Q).Good p ∧ p.length = RB d t + 1 ∧ p.head? = some z := by
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, h1⟩
    obtain ⟨n1, n2, n3, n4, n5⟩ := Shared.mem_simplePaths.1 (Shared.reverse_mem_simplePaths hl)
    refine ⟨l.reverse, h.good_of_path n1 n2 n4 (fun w hw => (h1 w (List.mem_reverse.1 hw)).1)
      (by omega), n5, n3⟩
  · rintro ⟨p, hp, h1, h2⟩
    refine ⟨p.reverse, Shared.reverse_mem_simplePaths (Shared.mem_simplePaths.2
      ⟨hp.1.nodup, hp.1.chain, h2, hp.2, h1⟩), fun w hw => ?_⟩
    have := hp.1.dom w (List.mem_reverse.1 hw)
    exact ⟨this.1, this.2.1⟩

/-- The candidates do not depend on the free set, as long as the query is regular. -/
theorem cand_eq_univ : cand G d t F Q = cand G d t univ Q := by
  ext z
  constructor
  · simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨l, hl, h1⟩
    exact ⟨l, hl, fun w hw => ⟨(h1 w hw).1, trivial⟩⟩
  · simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨l, hl, h1⟩
    obtain ⟨n1, n2, n3, n4, n5⟩ := Shared.mem_simplePaths.1 (Shared.reverse_mem_simplePaths hl)
    have hg := h.good_of_path n1 n2 n4 (fun w hw => (h1 w (List.mem_reverse.1 hw)).1) (by omega)
    exact ⟨l, hl, fun w hw => ⟨(h1 w hw).1, (hg.1.dom w (List.mem_reverse.2 hw)).2.1⟩⟩

/-- There are exactly `d ^ R` candidates. -/
theorem card_cand : (cand G d t F Q).card = d ^ RB d t := by
  set E := testEnv G d t lam F Q with hEdef
  have h1 : (E.ext (RB d t) [Q.2]).card = d ^ RB d t := by
    have h2 := Env.card_ext h.ok (RB d t) (p := [Q.2]) (by simp)
    rw [Env.mass_eq_one h.ok (h.safe h.good_root (by simp; omega)), one_mul] at h2
    exact_mod_cast h2
  rw [← h1]
  symm
  refine Finset.card_bij (fun q _ => q.headD Q.2) ?_ ?_ ?_
  · intro q hq
    obtain ⟨h2, -, h4⟩ := (Env.mem_ext h.ok (by simp)).1 hq
    refine h.mem_cand.2 ⟨q, h2, by rw [h4]; simp [add_comm], ?_⟩
    obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil h2.ne_nil
    simp
  · intro p hp q hq hpq
    obtain ⟨h2, -, h4⟩ := (Env.mem_ext h.ok (by simp)).1 hp
    obtain ⟨h5, -, h7⟩ := (Env.mem_ext h.ok (by simp)).1 hq
    refine h.unique h2 h5 (by rw [h4, h7]; simp; omega) ?_
    obtain ⟨a, p, rfl⟩ := List.exists_cons_of_ne_nil h2.ne_nil
    obtain ⟨b, q, rfl⟩ := List.exists_cons_of_ne_nil h5.ne_nil
    simpa using hpq
  · intro z hz
    obtain ⟨p, h2, h3, h4⟩ := h.mem_cand.1 hz
    refine ⟨p, (Env.mem_ext h.ok (by simp)).2 ⟨h2, ?_, by simp [h3, add_comm]⟩, ?_⟩
    · obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h2.2
      exact ⟨ys, hys.symm⟩
    · simp [List.headD_eq_head?_getD, h4]

/-- A walk that starts at level `j` and has at most `j` steps stays in the embedded tree. -/
theorem walk_good {l p : List V} (hp : (testEnv G d t lam F Q).Good p) (hl : l.IsChain G.Adj)
    (hhead : l.head? = p.head?) (h1 : l.length ≤ p.length)
    (h2 : p.length + l.length ≤ 8 * RB d t + 9) {w : V} (hw : w ∈ l) :
    ∃ q, (testEnv G d t lam F Q).Good q ∧ q.head? = some w ∧ p.length ≤ q.length + l.length ∧
      q.length ≤ p.length + l.length := by
  induction l generalizing p with
  | nil => simp at hw
  | cons a l ih =>
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨p, hp, by simpa using hhead.symm, by omega, by omega⟩
    cases l with
    | nil => simp at hw
    | cons b l =>
      obtain ⟨hab, hl'⟩ := List.isChain_cons_cons.1 hl
      match p, hp with
      | [], hp => exact absurd rfl hp.ne_nil
      | [c], hp => simp at h1
      | c :: v :: p, hp =>
        obtain rfl : a = c := by simpa using hhead
        simp only [List.length_cons] at h1 h2
        by_cases hbv : b = v
        · subst hbv
          obtain ⟨q, h3, h4, h5, h6⟩ := ih hp.tail hl' rfl (by simp; omega) (by simp; omega) hw
          simp only [List.length_cons] at h5 h6 ⊢
          exact ⟨q, h3, h4, by omega, by omega⟩
        · have hb := (h.safe (n := 1) hp (by simp; omega)).2.2 b (Env.mem_slots_cons.2 ⟨hbv, hab⟩)
          obtain ⟨q, h3, h4, h5, h6⟩ := ih (p := b :: a :: v :: p) hb hl' rfl (by simp; omega)
            (by simp; omega) hw
          simp only [List.length_cons] at h5 h6 ⊢
          exact ⟨q, h3, h4, by omega, by omega⟩

/-- The ball of radius `R` about a candidate lies in the embedded tree: it avoids the deleted set, is
free, and has large activities. -/
theorem ball {z w : V} (hz : z ∈ cand G d t F Q) {l : List V} (hl : l.IsChain G.Adj)
    (hhead : l.head? = some z) (hlen : l.length ≤ RB d t + 1) (hw : w ∈ l) :
    w ∉ Q.1 ∧ w ∈ F ∧ (1 - del t ^ 160) * lamC d ≤ lam w := by
  obtain ⟨p, hp, h1, h2⟩ := h.mem_cand.1 hz
  obtain ⟨q, hq, h3, -⟩ := h.walk_good hp hl (hhead.trans h2.symm) (by omega) (by omega) hw
  obtain ⟨a, q, rfl⟩ := List.exists_cons_of_ne_nil hq.ne_nil
  obtain rfl : a = w := by simpa using h3
  exact hq.1.dom _ List.mem_cons_self

/-- The candidates of a later query on the same branch are disjoint from the earlier ones, since the
earlier label has been deleted. -/
theorem cand_disjoint {F' : Finset V} {Q' : St V} (hQ' : Q'.2 ∈ Q.1) :
    Disjoint (cand G d t F' Q') (cand G d t F Q) := by
  refine Finset.disjoint_left.2 fun z h1 h2 => ?_
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨l, hl, -⟩ := h1
  obtain ⟨-, n2, n3, n4, n5⟩ := Shared.mem_simplePaths.1 (Shared.reverse_mem_simplePaths hl)
  exact (h.ball h2 n2 n3 (by omega) (List.mem_of_getLast? n4)).1 hQ'

end Regular

end CriticalMixing.HardCoreUpper
