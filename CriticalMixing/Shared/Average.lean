import CriticalMixing.Shared.Meeting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Averaging the bound of two meetings

The choices at the vertices are independent. At `v` the local choice `a : Λ` has weight `κ v a`, and
`nx a u` is the next vertex after arrival from `u`. `prob nx κ c j p` is the probability that the two
walks follow the path `c` with `j` edges from its two ends and meet at index `p`. The sum of these
probabilities over all paths between two vertices and all `p` is at most `2` (`sum_prob_le_two`).
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {Λ : Type} [Fintype Λ]

/-- Independent choices at distinct vertices multiply. -/
lemma sum_prod_indep {ι : Type} (κ : V → Λ → ℝ) (h1 : ∀ v, ∑ a, κ v a = 1) (c : ι → V)
    (I : Finset ι) (hc : Set.InjOn c I) (f : ι → Λ → ℝ) :
    ∑ ω : V → Λ, (∏ v, κ v (ω v)) * ∏ i ∈ I, f i (ω (c i)) =
      ∏ i ∈ I, ∑ a, κ (c i) a * f i a := by
  let g : V → Λ → ℝ := fun v a => if h : ∃ i ∈ I, c i = v then f h.choose a else 1
  have hg : ∀ i ∈ I, g (c i) = f i := by
    intro i hi
    have h : ∃ k ∈ I, c k = c i := ⟨i, hi, rfl⟩
    funext a
    simp only [g, dite_eq_left h]
    rw [hc h.choose_spec.1 hi h.choose_spec.2]
  have hg1 : ∀ v ∉ I.image c, g v = fun _ => 1 := by
    intro v hv
    funext a
    have h : ¬ ∃ i ∈ I, c i = v := by simpa using hv
    simp only [g, dite_eq_right h]
  have e1 : ∀ ω : V → Λ, ∏ i ∈ I, f i (ω (c i)) = ∏ v, g v (ω v) := by
    intro ω
    rw [← Finset.prod_subset (Finset.subset_univ (I.image c))
      (fun v _ hv => by rw [hg1 v hv]), Finset.prod_image hc]
    exact Finset.prod_congr rfl fun i hi => by rw [hg i hi]
  have e2 : ∏ i ∈ I, ∑ a, κ (c i) a * f i a = ∏ v, ∑ a, κ v a * g v a := by
    rw [← Finset.prod_subset (Finset.subset_univ (I.image c))
      (fun v _ hv => by rw [hg1 v hv]; simp [h1]), Finset.prod_image hc]
    exact Finset.prod_congr rfl fun i hi => by rw [hg i hi]
  rw [e2, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [e1, ← Finset.prod_mul_distrib]

lemma sum_prod_eq_one (κ : V → Λ → ℝ) (h1 : ∀ v, ∑ a, κ v a = 1) :
    ∑ ω : V → Λ, ∏ v, κ v (ω v) = 1 := by
  have := Finset.prod_univ_sum (fun _ : V => (univ : Finset Λ)) κ
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [h1]

/-- The probability that the walks follow `c` from its ends `0` and `j` and meet at index `p`. -/
def prob (nx : Λ → V → V) (κ : V → Λ → ℝ) (c : ℕ → V) (j p : ℕ) : ℝ :=
  ∏ i ∈ range (j + 1), ∑ a, κ (c i) a * if Loc c p i (nx a) then 1 else 0

omit [Fintype V] in
/-- The meetings of a fixed choice system, indexed by paths and meeting indices. -/
lemma card_events_le_two (T : V → V → V) (x z : V) (P : Finset (List V))
    (hP : ∀ l ∈ P, Joins x z l) :
    ((P.sigma fun l => Ico 1 (l.length - 1)).filter fun a =>
      ∀ i ≤ a.1.length - 1, Loc (pathFun z a.1) a.2 i (T (pathFun z a.1 i))).card ≤ 2 := by
  set s := (P.sigma fun l => Ico 1 (l.length - 1)).filter fun a =>
      ∀ i ≤ a.1.length - 1, Loc (pathFun z a.1) a.2 i (T (pathFun z a.1 i)) with hs
  have hmem : ∀ a ∈ s, Joins x z a.1 ∧ (1 ≤ a.2 ∧ a.2 < a.1.length - 1) ∧
      ∀ i ≤ a.1.length - 1, Loc (pathFun z a.1) a.2 i (T (pathFun z a.1 i)) := by
    intro a ha
    rw [hs, mem_filter, mem_sigma, mem_Ico] at ha
    exact ⟨hP _ ha.1.1, ha.1.2, ha.2⟩
  let φ : (Σ _ : List V, ℕ) → ℕ × ℕ := fun a => (a.2, a.1.length - 1 - a.2)
  have hinj : Set.InjOn φ s := by
    rintro ⟨l, p⟩ ha ⟨l', p'⟩ hb e
    obtain ⟨hl, ⟨hp, hpj⟩, hloc⟩ := hmem _ ha
    obtain ⟨hl', ⟨hp', hpj'⟩, hloc'⟩ := hmem _ hb
    simp only [φ, Prod.mk.injEq] at e
    simp only at hl hp hpj hloc hl' hp' hpj' hloc'
    obtain ⟨rfl, e⟩ := e
    have hlen : l.length = l'.length := by omega
    have hz := Joins.beyond z l (i := l.length - 1 + 1) (by omega)
    have hz' := Joins.beyond z l' (i := l'.length - 1 + 1) (by omega)
    have key : ∀ i < l.length, pathFun z l i = pathFun z l' i := by
      intro i hi
      rcases le_total i p with h | h
      · rw [← walk_left hl.zero hloc hpj.le i h, ← walk_left hl'.zero hloc' hpj'.le i h]
      · have h1 := walk_right hl.end_eq hz hloc hpj.le (l.length - 1 - i) (by omega)
        have h2 := walk_right hl'.end_eq hz' hloc' hpj'.le (l'.length - 1 - i) (by omega)
        rw [show l.length - 1 - (l.length - 1 - i) = i by omega] at h1
        rw [show l'.length - 1 - (l'.length - 1 - i) = i by omega, ← hlen] at h2
        rw [← h1, ← h2]
    have : l = l' := by
      refine List.ext_getElem hlen fun i h1 h2 => ?_
      have := key i h1
      rwa [Joins.pathFun_eq z l h1, Joins.pathFun_eq z l' h2] at this
    subst this
    rfl
  rw [← Finset.card_image_of_injOn hinj]
  refine card_meet_le_two T x z _ ?_
  rintro _ hb
  obtain ⟨⟨l, p⟩, ha, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨hl, ⟨hp, hpj⟩, hloc⟩ := hmem _ ha
  simp only at hl hp hpj hloc
  have hpos := hl.length_pos
  change Meet T x z p (l.length - 1 - p)
  exact meet_of_loc hl.zero hl.end_eq (Joins.beyond z l (by omega))
    (fun a ha b hb e => hl.inj (by omega) (by omega) e) hp hpj hloc

/-- **The averaged bound of two meetings.** -/
theorem sum_prob_le_two (nx : Λ → V → V) (κ : V → Λ → ℝ) (h0 : ∀ v a, 0 ≤ κ v a)
    (h1 : ∀ v, ∑ a, κ v a = 1) (x z : V) (P : Finset (List V)) (hP : ∀ l ∈ P, Joins x z l) :
    ∑ l ∈ P, ∑ p ∈ Ico 1 (l.length - 1), prob nx κ (pathFun z l) (l.length - 1) p ≤ 2 := by
  have e : ∀ l ∈ P, ∀ p, prob nx κ (pathFun z l) (l.length - 1) p =
      ∑ ω : V → Λ, (∏ v, κ v (ω v)) *
        if ∀ i ≤ l.length - 1, Loc (pathFun z l) p i (nx (ω (pathFun z l i))) then 1 else 0 := by
    intro l hl p
    have hpos := (hP l hl).length_pos
    rw [prob, ← sum_prod_indep κ h1 (pathFun z l) (range (l.length - 1 + 1))
      (fun a ha b hb e => (hP l hl).inj
        (by have := mem_range.1 (mem_coe.1 ha); omega)
        (by have := mem_range.1 (mem_coe.1 hb); omega) e)
      (fun i a => if Loc (pathFun z l) p i (nx a) then 1 else 0)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    rw [Finset.prod_ite_zero]
    simp
  calc ∑ l ∈ P, ∑ p ∈ Ico 1 (l.length - 1), prob nx κ (pathFun z l) (l.length - 1) p
      = ∑ a ∈ P.sigma fun l => Ico 1 (l.length - 1), ∑ ω : V → Λ, (∏ v, κ v (ω v)) *
        if ∀ i ≤ a.1.length - 1, Loc (pathFun z a.1) a.2 i (nx (ω (pathFun z a.1 i)))
          then 1 else 0 := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun p _ => e l hl p
    _ = ∑ ω : V → Λ, (∏ v, κ v (ω v)) *
        ∑ a ∈ P.sigma fun l => Ico 1 (l.length - 1),
          if ∀ i ≤ a.1.length - 1, Loc (pathFun z a.1) a.2 i (nx (ω (pathFun z a.1 i)))
            then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
    _ ≤ ∑ ω : V → Λ, (∏ v, κ v (ω v)) * 2 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => h0 _ _)
        rw [Finset.sum_boole]
        exact_mod_cast card_events_le_two (fun v => nx (ω v)) x z P hP
    _ = 2 := by rw [← Finset.sum_mul, sum_prod_eq_one κ h1, one_mul]

end CriticalMixing.Shared
