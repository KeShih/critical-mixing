import CriticalMixing.HardCore.Upper.Setup
import CriticalMixing.Shared.Counting

/-!
# Paths from a query as lists

`Ls V m` is the finset of all lists of length `m`, and `av d m F` is `d ^ (-m)` times the sum of `F` over it.
A path from the query `(A, x)` is the list `l` of the labels after `x`, with end `en x l`.

* `SL G ℓ A x l`: the path is simple, avoids `A`, and its labels have nonzero activity.
* `IL G ℓ A x l`: in addition `x :: l` is induced.
* `av_take_le`: each path has at most `d` extensions by a vertex, so prefixes are not over-counted.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Shared (IsInduced)

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Lists of a given length -/

/-- All lists of length `m`. -/
def Ls (V : Type) [Fintype V] [DecidableEq V] : ℕ → Finset (List V)
  | 0 => {[]}
  | m + 1 => (univ ×ˢ Ls V m).image fun p => p.1 :: p.2

theorem mem_Ls {m : ℕ} {l : List V} : l ∈ Ls V m ↔ l.length = m := by
  induction m generalizing l with
  | zero => simp [Ls]
  | succ m ih =>
    simp only [Ls, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨u, l', h, rfl⟩
      simp [ih.1 h]
    · intro h
      cases l with
      | nil => simp at h
      | cons u l' => exact ⟨u, l', ih.2 (by simpa using h), rfl⟩

theorem sum_Ls_succ (m : ℕ) (F : List V → ℝ) :
    ∑ l ∈ Ls V (m + 1), F l = ∑ u, ∑ l ∈ Ls V m, F (u :: l) := by
  rw [Ls, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
  simpa using h

theorem sum_Ls_snoc (m : ℕ) (F : List V → ℝ) :
    ∑ l ∈ Ls V (m + 1), F l = ∑ l ∈ Ls V m, ∑ u, F (l ++ [u]) := by
  induction m generalizing F with
  | zero => rw [sum_Ls_succ]; simp [Ls]
  | succ m ih =>
    rw [sum_Ls_succ, sum_Ls_succ]
    exact Finset.sum_congr rfl fun u _ => by rw [ih]; rfl

/-- The weighted sum over all lists of length `m`. -/
def av (d m : ℕ) (F : List V → ℝ) : ℝ := (∑ l ∈ Ls V m, F l) / (d : ℝ) ^ m

theorem av_nonneg {d m : ℕ} {F : List V → ℝ} (h : ∀ l, l.length = m → 0 ≤ F l) : 0 ≤ av d m F :=
  div_nonneg (Finset.sum_nonneg fun l hl => h l (mem_Ls.1 hl)) (by positivity)

theorem av_mono {d m : ℕ} {F F' : List V → ℝ} (h : ∀ l, l.length = m → F l ≤ F' l) :
    av d m F ≤ av d m F' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun l hl => h l (mem_Ls.1 hl)) (by positivity)

theorem av_congr {d m : ℕ} {F F' : List V → ℝ} (h : ∀ l, l.length = m → F l = F' l) :
    av d m F = av d m F' := le_antisymm (av_mono fun l hl => (h l hl).le) (av_mono fun l hl => (h l hl).ge)

theorem av_add (d m : ℕ) (F F' : List V → ℝ) :
    av d m (fun l => F l + F' l) = av d m F + av d m F' := by
  simp only [av, Finset.sum_add_distrib, add_div]

theorem av_sub (d m : ℕ) (F F' : List V → ℝ) :
    av d m (fun l => F l - F' l) = av d m F - av d m F' := by
  simp only [av, Finset.sum_sub_distrib, sub_div]

theorem av_mul_left (d m : ℕ) (c : ℝ) (F : List V → ℝ) :
    av d m (fun l => c * F l) = c * av d m F := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

theorem av_sum {ι : Type} (d m : ℕ) (s : Finset ι) (F : ι → List V → ℝ) :
    av d m (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, av d m (F i) := by
  simp only [av]
  rw [Finset.sum_comm, Finset.sum_div]

theorem av_zero (d : ℕ) (F : List V → ℝ) : av d 0 F = F [] := by simp [av, Ls]

theorem av_succ (d m : ℕ) (F : List V → ℝ) :
    av d (m + 1) F = (∑ u, av d m fun l => F (u :: l)) / d := by
  simp only [av, sum_Ls_succ, ← Finset.sum_div, div_div, pow_succ]

theorem av_snoc (d m : ℕ) (F : List V → ℝ) :
    av d (m + 1) F = av d m fun l => (∑ u, F (l ++ [u])) / d := by
  simp only [av, sum_Ls_snoc, ← Finset.sum_div, div_div, pow_succ']

/-! ## Induced lists -/

theorem isInduced_singleton (G : SimpleGraph V) (x : V) : IsInduced G [x] := by
  intro i j hj hij
  simp at hj
  omega

theorem isInduced_cons_cons {G : SimpleGraph V} {x u : V} {l : List V} :
    IsInduced G (x :: u :: l) ↔ (∀ v ∈ l, ¬G.Adj x v) ∧ IsInduced G (u :: l) := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun i j hj hij => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have := h 0 (k + 2) (by simp only [List.length_cons]; omega) (by omega)
      simpa using this
    · have := h (i + 1) (j + 1) (by simp only [List.length_cons] at hj ⊢; omega) (by omega)
      simpa only [List.getElem_cons_succ] using this
  · rintro ⟨h1, h2⟩ i j hj hij
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simpa using h1 _ (List.getElem_mem (by simp only [List.length_cons] at hj; omega))
    | succ i =>
      simpa only [List.getElem_cons_succ] using
        h2 i j (by simp only [List.length_cons] at hj ⊢; omega) (by omega)

theorem isInduced_snoc {G : SimpleGraph V} {p : List V} {u : V} :
    IsInduced G (p ++ [u]) ↔ IsInduced G p ∧ ∀ v ∈ p.dropLast, ¬G.Adj v u := by
  constructor
  · intro h
    refine ⟨fun i j hj hij => ?_, fun v hv => ?_⟩
    · have := h i j (by simp; omega) hij
      rwa [List.getElem_append_left (by omega), List.getElem_append_left hj] at this
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [List.length_dropLast] at hk
      have := h k p.length (by simp) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl] at this
      simpa using this
  · rintro ⟨h1, h2⟩ i j hj hij
    rw [List.length_append, List.length_singleton] at hj
    rw [List.getElem_append_left (by omega)]
    by_cases hjp : j < p.length
    · rw [List.getElem_append_left hjp]
      exact h1 i j hjp hij
    · have hj' : j = p.length := by omega
      subst hj'
      have hm : p[i] ∈ p.dropLast := by
        rw [← List.getElem_dropLast (by rw [List.length_dropLast]; omega)]
        exact List.getElem_mem _
      simpa using h2 _ hm

/-! ## Paths from a query -/

/-- The end of the path `x :: l`. -/
def en (x : V) (l : List V) : V := l.getLastD x

@[simp] theorem en_nil (x : V) : en x [] = x := rfl
@[simp] theorem en_cons (x u : V) (l : List V) : en x (u :: l) = en u l :=
  List.getLastD_cons
@[simp] theorem en_snoc (x u : V) (l : List V) : en x (l ++ [u]) = u := by simp [en]

theorem en_mem (x : V) (l : List V) : en x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons u l ih => rw [en_cons]; exact List.mem_cons_of_mem _ (ih u)

/-- Simple paths from `x` that avoid `A` and have nonzero activities after the start. -/
def SL (G : SimpleGraph V) (ℓ : V → ℝ) (A : Finset V) (x : V) (l : List V) : Prop :=
  (x :: l).Nodup ∧ (x :: l).IsChain G.Adj ∧ ∀ v ∈ l, v ∉ A ∧ ℓ v ≠ 0

/-- Induced paths of the same kind. -/
def IL (G : SimpleGraph V) (ℓ : V → ℝ) (A : Finset V) (x : V) (l : List V) : Prop :=
  SL G ℓ A x l ∧ IsInduced G (x :: l)

variable {G : SimpleGraph V} {ℓ : V → ℝ} {A : Finset V} {x : V}

theorem SL_nil : SL G ℓ A x [] := by simp [SL]

theorem IL_nil : IL G ℓ A x [] := ⟨SL_nil, isInduced_singleton G x⟩

theorem SL_cons {u : V} {l : List V} :
    SL G ℓ A x (u :: l) ↔ G.Adj x u ∧ (u ∉ A ∧ ℓ u ≠ 0) ∧ x ∉ l ∧ SL G ℓ A u l := by
  simp only [SL, List.nodup_cons, List.isChain_cons_cons, List.mem_cons, not_or, forall_eq_or_imp]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    exact ⟨h5, h7, h2, ⟨h3, h4⟩, h6, h8⟩
  · rintro ⟨h5, h7, h2, ⟨h3, h4⟩, h6, h8⟩
    exact ⟨⟨⟨h5.ne, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩

theorem isChain_snoc {u : V} {l : List V} :
    (x :: (l ++ [u])).IsChain G.Adj ↔ (x :: l).IsChain G.Adj ∧ G.Adj (en x l) u := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih => simp only [List.cons_append, List.isChain_cons_cons, ih, en_cons, and_assoc]

theorem SL_snoc {u : V} {l : List V} :
    SL G ℓ A x (l ++ [u]) ↔
      SL G ℓ A x l ∧ G.Adj (en x l) u ∧ u ∉ x :: l ∧ u ∉ A ∧ ℓ u ≠ 0 := by
  have h : (x :: (l ++ [u])).Nodup ↔ (x :: l).Nodup ∧ u ∉ x :: l := by
    rw [← List.cons_append, List.nodup_append]
    simp only [List.nodup_singleton, List.mem_singleton, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 u h u rfl rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a ha b hb hab => h2 (hb ▸ hab ▸ ha)⟩
  simp only [SL, h, isChain_snoc, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    exact ⟨⟨h1, h3, fun v hv => h5 v (Or.inl hv)⟩, h4, h2, h5 u (Or.inr rfl)⟩
  · rintro ⟨⟨h1, h3, h5⟩, h4, h2, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, fun v hv => hv.elim (h5 v) fun h => h ▸ h6⟩

theorem IL_snoc {u : V} {l : List V} :
    IL G ℓ A x (l ++ [u]) ↔ IL G ℓ A x l ∧ SL G ℓ A x (l ++ [u]) ∧
      ∀ v ∈ (x :: l).dropLast, ¬G.Adj v u := by
  unfold IL
  rw [← List.cons_append, isInduced_snoc, SL_snoc]
  tauto

theorem SL_mono {B : Finset V} {l : List V} (h : SL G ℓ B x l) (hAB : A ⊆ B) : SL G ℓ A x l :=
  ⟨h.1, h.2.1, fun v hv => ⟨fun hA => (h.2.2 v hv).1 (hAB hA), (h.2.2 v hv).2⟩⟩

theorem SL_one {l : List V} (h : SL G ℓ A x l) : SL G (fun _ => 1) A x l :=
  ⟨h.1, h.2.1, fun v hv => ⟨(h.2.2 v hv).1, one_ne_zero⟩⟩

theorem IL_one {l : List V} (h : IL G ℓ A x l) : IL G (fun _ => 1) A x l := ⟨SL_one h.1, h.2⟩

theorem SL_take {l : List V} (h : SL G ℓ A x l) (j : ℕ) : SL G ℓ A x (l.take j) := by
  refine ⟨?_, ?_, fun v hv => h.2.2 v (List.mem_of_mem_take hv)⟩
  · exact h.1.sublist ((List.take_sublist j l).cons_cons x)
  · exact h.2.1.prefix ((List.prefix_cons_inj x).2 (List.take_prefix j l))

/-- A path has at most `d` extensions, if it has an edge or if its start has a deleted neighbour. -/
theorem card_ext_le {d : ℕ} (hG : ∀ v, G.degree v ≤ d + 1) {l : List V}
    (h : l ≠ [] ∨ ∃ w ∈ A, G.Adj x w) (hl : SL G ℓ A x l) :
    (univ.filter fun u => SL G ℓ A x (l ++ [u])).card ≤ d := by
  obtain ⟨w, hw, hwu⟩ : ∃ w, G.Adj (en x l) w ∧ ∀ u, SL G ℓ A x (l ++ [u]) → u ≠ w := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
    · obtain ⟨w, hw, hxw⟩ := h.resolve_left (by simp)
      exact ⟨w, hxw, fun u hu huw => (SL_snoc.1 hu).2.2.2.1 (huw ▸ hw)⟩
    · rw [List.concat_eq_append] at hl ⊢
      refine ⟨en x l', ?_, fun u hu huw => ?_⟩
      · rw [en_snoc]; exact (SL_snoc.1 hl).2.1.symm
      · refine (SL_snoc.1 hu).2.2.1 (huw ▸ ?_)
        rw [← List.cons_append]
        exact List.mem_append_left _ (en_mem x l')
  have hsub : (univ.filter fun u => SL G ℓ A x (l ++ [u])) ⊆ (G.neighborFinset (en x l)).erase w := by
    intro u hu
    rw [mem_filter] at hu
    rw [mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hwu u hu.2, (SL_snoc.1 hu.2).2.1⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_erase_of_mem (by simpa using hw), G.card_neighborFinset_eq_degree]
  have := hG (en x l)
  omega

/-- Completions: a function of a prefix of length `j` is summed over the paths of length `j`. -/
theorem av_take_le {d : ℕ} (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (P : List V → Prop)
    (hP : ∀ l, P l → SL G ℓ A x l) (hP' : ∀ l u, P (l ++ [u]) → P l) {j m : ℕ} (hjm : j ≤ m)
    (h : 1 ≤ j ∨ ∃ w ∈ A, G.Adj x w) (F : List V → ℝ) (hF : ∀ l, 0 ≤ F l) :
    av d m (fun l => if P l then F (l.take j) else 0) ≤ av d j fun l => if P l then F l else 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  induction m, hjm using Nat.le_induction with
  | base =>
    refine av_mono fun l hl => ?_
    rw [List.take_of_length_le hl.le]
  | succ m hjm ih =>
    refine le_trans ?_ ih
    rw [av_snoc]
    refine av_mono fun l hl => ?_
    rw [div_le_iff₀ hd']
    have e : ∀ u, (l ++ [u]).take j = l.take j := fun u =>
      List.take_append_of_le_length (by omega)
    simp only [e]
    by_cases hPl : P l
    · rw [ite_eq_left hPl, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (F _)]
      refine mul_le_mul_of_nonneg_right ?_ (hF _)
      have h1 := card_ext_le (ℓ := ℓ) hG (l := l) (h.imp_left fun hj hl' => by
        subst hl'; simp at hl; omega) (hP l hPl)
      exact_mod_cast (Finset.card_le_card (Finset.monotone_filter_right _ fun u _ hu => hP _ hu)).trans h1
    · rw [ite_eq_right hPl, zero_mul]
      refine (Finset.sum_eq_zero fun u _ => ite_eq_right fun hu => hPl (hP' l u hu)).le

theorem SL_of_snoc (l : List V) (u : V) (h : SL G ℓ A x (l ++ [u])) : SL G ℓ A x l := (SL_snoc.1 h).1

theorem IL_of_snoc (l : List V) (u : V) (h : IL G ℓ A x (l ++ [u])) : IL G ℓ A x l := (IL_snoc.1 h).1

theorem IL_take {l : List V} (h : IL G ℓ A x l) (j : ℕ) : IL G ℓ A x (l.take j) := by
  refine ⟨SL_take h.1 j, fun a b hb hab => ?_⟩
  have e : x :: l.take j = (x :: l).take (j + 1) := rfl
  simp only [e, List.getElem_take]
  exact h.2 a b _ hab

/-- The simple paths from a nontop query have total weight at most one. -/
theorem av_SL_le_one {d : ℕ} (hd : 1 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (m : ℕ)
    (h : ∃ w ∈ A, G.Adj x w) : av d m (fun l => if SL G ℓ A x l then (1 : ℝ) else 0) ≤ 1 := by
  refine (av_take_le hd hG _ (fun _ h => h) SL_of_snoc (Nat.zero_le m) (Or.inr h) (fun _ => 1)
    fun _ => zero_le_one).trans ?_
  rw [av_zero]
  split_ifs <;> norm_num

theorem mem_simplePaths_of_SL {l : List V} (h : SL G ℓ A x l) {z : V} (hz : en x l = z) :
    x :: l ∈ Shared.simplePaths G x z l.length := by
  refine Shared.mem_simplePaths.2 ⟨h.1, h.2.1, rfl, ?_, rfl⟩
  rw [← hz]
  clear hz h
  induction l generalizing x with
  | nil => rfl
  | cons u l ih => rw [List.getLast?_cons_cons, en_cons]; exact ih

end CriticalMixing.HardCoreUpper.High
