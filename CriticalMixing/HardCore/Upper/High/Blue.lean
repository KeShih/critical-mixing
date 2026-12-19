import CriticalMixing.HardCore.Upper.High.Tests
import CriticalMixing.HardCore.Upper.Rounds.Coins

/-!
# The blue score for a fixed completion

Fix the first record and a completion `X` that passes the test.

* `BigP`: good paths with at least `(1 - 8 δ) m` occupied vertices in `U ∩ F`. They have mass at least `1 - 2 δ`.
* `exists_tests`: each such path gets a set `Te l` of `N` sites, centers or occupied vertices of `U ∩ F`.
* `hit d m P Te B`: the mass of the paths in `P` whose test set meets the blue set `B`.
* `hit_le_score`: this is at most the blue score. `hit_mean_ge`, `hit_tail`: its mean, and the deviation bound.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.High

open Rounds (avg avg_empty avg_insert avg_congr avg_mul avg_add avg_sum avg_const exp_le_quad)

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {ℓ : V → ℝ} {t : ℝ} {Q : St V} {X : V → Bool}

/-- The occupied vertices of `U ∩ F`. -/
def occU (G : SimpleGraph V) (t : ℝ) (ℓ : V → ℝ) (Q : St V) (X : V → Bool) (l : List V) : Finset V :=
  (nbr G (jB t) (mB t) Q.2 l).filter fun z => ℓ z ≠ 0 ∧ X z = true

/-- Good paths with many occupied vertices in `U ∩ F`. -/
def BigP (G : SimpleGraph V) (t : ℝ) (ℓ : V → ℝ) (Q : St V) (X : V → Bool) (l : List V) : Prop :=
  GoodP G t ℓ Q l ∧ (1 - 8 * del t) * mB t ≤ ((occU G t ℓ Q X l).card : ℝ)

/-- A completion that passes the test has many occupied vertices on most good paths. -/
theorem big_mass (hδ : 0 < del t) (hm : 1 ≤ mB t) (hQ : Nontop G Q)
    (hgood : 1 - del t ≤ av d (mB t) fun l => if GoodP G t ℓ Q l then (1 : ℝ) else 0)
    (hU : UQ t (occ (hc G ℓ)) (rhoT G d t ℓ Q) (cT G t ℓ Q) X ≤ del t ^ 2) :
    1 - 2 * del t ≤ av d (mB t) fun l => if BigP G t ℓ Q X l then (1 : ℝ) else 0 := by
  have hm0 : (0 : ℝ) < mB t := by exact_mod_cast hm
  set F : List V → ℝ := fun l => max (∑ z, (if z ∈ nbr G (jB t) (mB t) Q.2 l ∧ ℓ z ≠ 0 then
    (mB t : ℝ)⁻¹ else 0) * (occ (hc G ℓ) z - if X z = true then 1 else 0) - del t) 0 with hF
  have h1 : UQ t (occ (hc G ℓ)) (rhoT G d t ℓ Q) (cT G t ℓ Q) X =
      av d (mB t) fun l => if Nontop G Q ∧ GoodP G t ℓ Q l then F l else 0 := by
    rw [← sum_rhoT]; rfl
  have h2 : del t * av d (mB t) (fun l => if GoodP G t ℓ Q l ∧ ¬BigP G t ℓ Q X l then (1 : ℝ) else 0) ≤
      del t ^ 2 := by
    refine le_trans ?_ (h1 ▸ hU)
    rw [← av_mul_left]
    refine av_mono fun l _ => ?_
    by_cases hg : GoodP G t ℓ Q l
    swap
    · simp [hg]
    rw [ite_eq_left (⟨hQ, hg⟩ : Nontop G Q ∧ GoodP G t ℓ Q l)]
    by_cases hb : BigP G t ℓ Q X l
    · rw [ite_eq_right fun h => h.2 hb, mul_zero]; exact le_max_right _ _
    rw [ite_eq_left ⟨hg, hb⟩, mul_one]
    refine le_trans ?_ (le_max_left _ _)
    have h3 : ((occU G t ℓ Q X l).card : ℝ) < (1 - 8 * del t) * mB t :=
      not_le.1 fun h => hb ⟨hg, h⟩
    have h4 : ∑ z, (if z ∈ nbr G (jB t) (mB t) Q.2 l ∧ ℓ z ≠ 0 then (mB t : ℝ)⁻¹ else 0) *
        (occ (hc G ℓ) z - if X z = true then 1 else 0) =
        (mB t : ℝ)⁻¹ * (∑ z ∈ (nbr G (jB t) (mB t) Q.2 l).filter (fun z => ℓ z ≠ 0),
          occ (hc G ℓ) z - (occU G t ℓ Q X l).card) := by
      have e1 : ((occU G t ℓ Q X l).card : ℝ) =
          ∑ z ∈ (nbr G (jB t) (mB t) Q.2 l).filter (fun z => ℓ z ≠ 0), if X z = true then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_filter]; rfl
      rw [e1, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter,
        ← Finset.sum_filter_add_sum_filter_not univ (· ∈ nbr G (jB t) (mB t) Q.2 l),
        Finset.sum_eq_zero (s := univ.filter fun z => z ∉ nbr G (jB t) (mB t) Q.2 l) fun z hz => by
          rw [ite_eq_right fun h => (Finset.mem_filter.1 hz).2 h.1, zero_mul], add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hz0 : ℓ z = 0 <;> simp [hz, hz0]
    rw [h4]
    have h5 : 2 * del t * mB t ≤ ∑ z ∈ (nbr G (jB t) (mB t) Q.2 l).filter (fun z => ℓ z ≠ 0),
        occ (hc G ℓ) z - (occU G t ℓ Q X l).card := by linarith [hg.2]
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hm0.le)
    have h7 : (mB t : ℝ)⁻¹ * (2 * del t * mB t) = 2 * del t := by field_simp
    linarith
  have h3 : av d (mB t) (fun l => if GoodP G t ℓ Q l ∧ ¬BigP G t ℓ Q X l then (1 : ℝ) else 0) ≤
      del t := by
    refine le_of_mul_le_mul_left ?_ hδ
    rwa [← sq]
  have h4 : av d (mB t) (fun l => if GoodP G t ℓ Q l then (1 : ℝ) else 0) =
      av d (mB t) (fun l => if GoodP G t ℓ Q l ∧ ¬BigP G t ℓ Q X l then (1 : ℝ) else 0) +
        av d (mB t) fun l => if BigP G t ℓ Q X l then (1 : ℝ) else 0 := by
    rw [← av_add]
    refine av_congr fun l _ => ?_
    by_cases h5 : BigP G t ℓ Q X l
    · simp [h5, h5.1]
    · by_cases h6 : GoodP G t ℓ Q l <;> simp [h5, h6]
  linarith

/-! ## Test sets -/

theorem card_cen {j₀ m : ℕ} {x : V} {l : List V} (h : (x :: l).Nodup) (hm : l.length = m) :
    (cen j₀ m x l).card = m - j₀ := by
  rw [cen, Finset.card_image_of_injOn, Nat.card_Ico]
  intro a ha b hb hab
  have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 ha)).2
  have h2 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hb)).2
  exact pos_inj h (by omega) (by omega) hab

/-- The number of tested sites on a path. -/
def numT (t : ℝ) : ℕ := ⌈(2 - 11 * del t) * mB t⌉₊

/-- Every path in `BigP` has `numT t` centers and occupied vertices of `U ∩ F`. -/
theorem exists_tests (hj : (jB t : ℝ) ≤ 2 * del t * mB t) (hδ1 : del t ≤ 1 / 2000)
    (hδm : 1 ≤ del t * mB t) : ∃ Te : List V → Finset V, ∀ l, l.length = mB t → BigP G t ℓ Q X l →
      Te l ⊆ cen (jB t) (mB t) Q.2 l ∪ occU G t ℓ Q X l ∧ (Te l).card = numT t := by
  have h : ∀ l, ∃ T : Finset V, l.length = mB t → BigP G t ℓ Q X l →
      T ⊆ cen (jB t) (mB t) Q.2 l ∪ occU G t ℓ Q X l ∧ T.card = numT t := fun l => by
    by_cases hl : l.length = mB t ∧ BigP G t ℓ Q X l
    swap
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
    obtain ⟨hlen, hb⟩ := hl
    have hdisj : Disjoint (cen (jB t) (mB t) Q.2 l) (occU G t ℓ Q X l) := by
      refine Finset.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact (mem_nbr.1 (Finset.mem_filter.1 hz').1).1 (en_take_mem l j)
    have hm0 : (0 : ℝ) ≤ mB t := Nat.cast_nonneg _
    have hjm : jB t ≤ mB t := by
      have : (jB t : ℝ) ≤ mB t := by nlinarith
      exact_mod_cast this
    have hcard : numT t ≤ (cen (jB t) (mB t) Q.2 l ∪ occU G t ℓ Q X l).card := by
      rw [Finset.card_union_of_disjoint hdisj, card_cen hb.1.1.1.1 hlen, numT, Nat.ceil_le]
      push_cast [Nat.cast_sub hjm]
      have := hb.2
      linarith
    obtain ⟨T, hT, hT'⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨T, fun _ _ => ⟨hT, hT'⟩⟩
  choose Te hTe using h
  exact ⟨Te, hTe⟩

/-- The mass of the paths in `P` whose test set meets `B`. -/
def hit (d m : ℕ) (P : List V → Prop) (Te : List V → Finset V) (B : Finset V) : ℝ :=
  av d m fun l => if P l ∧ (Te l ∩ B).Nonempty then 1 else 0

section Tests

variable {lam : V → ℝ} {S E : Finset V} {Te : List V → Finset V}

/-- The tested sites are not revealed in the first record. -/
theorem tests_subset {r : ℝ} (hj : 1 ≤ jB t) {l : List V} (hlen : l.length = mB t)
    (hb : BigP G t (act G lam r (obs X S E)) Q X l)
    (hT : Te l ⊆ cen (jB t) (mB t) Q.2 l ∪ occU G t (act G lam r (obs X S E)) Q X l) :
    Te l ⊆ Sᶜ := by
  intro z hz
  rw [Finset.mem_compl]
  intro hzS
  rcases Finset.mem_union.1 (hT hz) with h | h
  · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj'
    exact (hb.1.1.1.2.2 _ (en_take_mem_tail (hj.trans h1) (by omega))).2 (act_eq_zero_of_mem hzS)
  · exact (Finset.mem_filter.1 h).2.1 (act_eq_zero_of_mem hzS)

/-- A blue hit puts the mark of the path on a blue site. -/
theorem hit_le_score {r : ℝ} (hj : 1 ≤ jB t) (hTe : ∀ l, l.length = mB t →
      BigP G t (act G lam r (obs X S E)) Q X l →
      Te l ⊆ cen (jB t) (mB t) Q.2 l ∪ occU G t (act G lam r (obs X S E)) Q X l) (B : Finset V) :
    hit d (mB t) (BigP G t (act G lam r (obs X S E)) Q X) Te B ≤
      ∑ z ∈ B, score G d (jB t) (mB t) Q (obs X (S ∪ B) E) z := by
  simp only [hit, score]
  rw [← av_sum]
  refine av_mono fun l hlen => ?_
  have hnn : ∀ z ∈ B, (0 : ℝ) ≤ if IL G (fun _ => 1) Q.1 Q.2 l ∧
      mark G (jB t) (mB t) Q.2 l (obs X (S ∪ B) E) z then 1 else 0 :=
    fun z _ => by split_ifs <;> norm_num
  split_ifs with h
  swap
  · exact Finset.sum_nonneg hnn
  obtain ⟨hb, z₀, hz₀⟩ := h
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hz₀
  have hSB : z₀ ∈ S ∪ B := Finset.mem_union_right _ h2
  have hq : (qual G (jB t) (mB t) Q.2 l (obs X (S ∪ B) E)).Nonempty := by
    refine ⟨z₀, Finset.mem_union.2 ?_⟩
    rcases Finset.mem_union.1 (hTe l hlen hb h1) with h3 | h3
    · exact Or.inl (Finset.mem_inter.2 ⟨h3, hSB⟩)
    · obtain ⟨h4, -, h5⟩ := Finset.mem_filter.1 h3
      exact Or.inr (Finset.mem_inter.2 ⟨h4, Finset.mem_filter.2 ⟨hSB, h5⟩⟩)
  have hmk : mark G (jB t) (mB t) Q.2 l (obs X (S ∪ B) E) hq.choose := ⟨hq, rfl⟩
  have hmem := hq.choose_spec
  have hSB' : hq.choose ∈ S ∪ B := by
    rcases Finset.mem_union.1 hmem with h3 | h3
    · exact (Finset.mem_inter.1 h3).2
    · exact (Finset.mem_filter.1 (Finset.mem_inter.1 h3).2).1
  have hB : hq.choose ∈ B := (Finset.mem_union.1 hSB').resolve_left fun hS =>
    not_SL_of_red (A := Q.1) (lam := lam) (r := r) hj hlen hmem hS hb.1.1.1
  refine le_trans ?_ (Finset.single_le_sum hnn hB)
  rw [ite_eq_left ⟨IL_one hb.1.1, hmk⟩]

end Tests

/-! ## Independent coins -/

/-- The probability that a random set misses `T`. -/
theorem avg_miss (u : ℝ) (A : Finset V) : ∀ T ⊆ A,
    avg u A (fun B => if (T ∩ B).Nonempty then 0 else 1) = (1 - u) ^ T.card := by
  induction A using Finset.induction_on with
  | empty =>
    intro T hT
    rw [Finset.subset_empty.1 hT, avg_empty]
    simp
  | insert z A hz ih =>
    intro T hT
    rw [avg_insert hz]
    by_cases hzT : z ∈ T
    · have hT' : T.erase z ⊆ A := fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
        exact (Finset.mem_insert.1 (hT h2)).resolve_left h1
      rw [← Finset.card_erase_add_one hzT, pow_succ, ← ih _ hT', mul_comm, ← avg_mul]
      refine avg_congr fun B hB => ?_
      have h1 : (T ∩ insert z B).Nonempty :=
        ⟨z, Finset.mem_inter.2 ⟨hzT, Finset.mem_insert_self z B⟩⟩
      have h2 : T ∩ B = T.erase z ∩ B := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨h3, h4⟩
          exact ⟨⟨fun h => hz (h ▸ hB h4), h3⟩, h4⟩
        · rintro ⟨⟨-, h3⟩, h4⟩
          exact ⟨h3, h4⟩
      rw [ite_eq_left h1, h2, mul_zero, zero_add]
    · have hT' : T ⊆ A := fun x hx =>
        (Finset.mem_insert.1 (hT hx)).resolve_left fun h => hzT (h ▸ hx)
      rw [← ih T hT']
      refine avg_congr fun B _ => ?_
      have h2 : T ∩ insert z B = T ∩ B := Finset.inter_insert_of_notMem hzT
      rw [h2]
      ring

theorem avg_av {d m : ℕ} (u : ℝ) (A : Finset V) (F : List V → Finset V → ℝ) :
    avg u A (fun B => av d m fun l => F l B) = av d m fun l => avg u A (F l) := by
  simp only [av, div_eq_inv_mul]
  rw [avg_mul, avg_sum]

theorem hit_mean_ge {m N : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hN : u * N ≤ 1) {A : Finset V}
    {P : List V → Prop} {Te : List V → Finset V}
    (hT : ∀ l, l.length = m → P l → Te l ⊆ A ∧ (Te l).card = N) :
    (u * N - (u * N) ^ 2) * av d m (fun l => if P l then (1 : ℝ) else 0) ≤ avg u A (hit d m P Te) := by
  have e : avg u A (hit d m P Te) =
      av d m fun l => avg u A fun B => if P l ∧ (Te l ∩ B).Nonempty then (1 : ℝ) else 0 := avg_av u A _
  rw [e, ← av_mul_left]
  refine av_mono fun l hl => ?_
  by_cases hP : P l
  swap
  · simp only [hP, false_and, ite_false, mul_zero, avg_const, le_refl]
  obtain ⟨h1, h2⟩ := hT l hl hP
  have h3 : avg u A (fun B => if P l ∧ (Te l ∩ B).Nonempty then (1 : ℝ) else 0) = 1 - (1 - u) ^ N := by
    rw [← h2, ← avg_miss u A _ h1, eq_sub_iff_add_eq, ← avg_add]
    refine (avg_congr fun B _ => ?_).trans (avg_const u 1 A)
    by_cases h : (Te l ∩ B).Nonempty <;> simp [hP, h]
  rw [h3, ite_eq_left hP, mul_one]
  have hy : 0 ≤ u * N := mul_nonneg hu0 (Nat.cast_nonneg N)
  have h4 : (1 - u) ^ N ≤ Real.exp (-(u * N)) := by
    calc (1 - u) ^ N ≤ Real.exp (-u) ^ N :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg u) N
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h5 := exp_le_quad (x := -(u * N)) (by rw [abs_neg, abs_of_nonneg hy]; exact hN)
  nlinarith

/-- The deviation bound for the mass of the hit paths. -/
theorem hit_tail {c : ℝ} (hc0 : 0 < c) (hdev : ∀ (A : Finset V) (u b s : ℝ)
      (a : V → ℝ) (f : Finset V → ℝ), 0 ≤ u → u ≤ 1 → 0 < s → 0 < b → (∀ z ∈ A, 0 ≤ a z ∧ a z ≤ b) →
      (∀ z ∈ A, ∀ B ⊆ A, |f (insert z B) - f (B.erase z)| ≤ a z) →
      avg u A (fun B => if s ≤ |f B - avg u A f| then 1 else 0) ≤
        2 * Real.exp (-(c * s ^ 2 / (u * ∑ z ∈ A, a z ^ 2 + b * s))))
    {m N : ℕ} {u b s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 0 < s) (hb : 0 < b) (A : Finset V)
    {P : List V → Prop} {Te : List V → Finset V}
    (hT : ∀ l, l.length = m → P l → (Te l).card = N)
    (hP : av d m (fun l => if P l then (1 : ℝ) else 0) ≤ 1)
    (hTb : ∀ z, av d m (fun l => if P l ∧ z ∈ Te l then (1 : ℝ) else 0) ≤ b) :
    avg u A (fun B => if s ≤ |hit d m P Te B - avg u A (hit d m P Te)| then 1 else 0) ≤
      2 * Real.exp (-(c * s ^ 2 / (u * (b * N) + b * s))) := by
  set a : V → ℝ := fun z => av d m fun l => if P l ∧ z ∈ Te l then (1 : ℝ) else 0 with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => av_nonneg fun l _ => by split_ifs <;> norm_num
  have hlip : ∀ z ∈ A, ∀ B ⊆ A, |hit d m P Te (insert z B) - hit d m P Te (B.erase z)| ≤ a z := by
    intro z _ B _
    rw [hit, hit, ← av_sub, abs_le, ← neg_one_mul, ← av_mul_left]
    have key : ∀ l : List V,
        (0 : ℝ) ≤ (if P l ∧ (Te l ∩ insert z B).Nonempty then (1 : ℝ) else 0) -
          (if P l ∧ (Te l ∩ B.erase z).Nonempty then (1 : ℝ) else 0) ∧
        (if P l ∧ (Te l ∩ insert z B).Nonempty then (1 : ℝ) else 0) -
          (if P l ∧ (Te l ∩ B.erase z).Nonempty then (1 : ℝ) else 0) ≤
          if P l ∧ z ∈ Te l then (1 : ℝ) else 0 := by
      intro l
      by_cases hPl : P l
      swap
      · simp [hPl]
      have h1 : (Te l ∩ B.erase z).Nonempty → (Te l ∩ insert z B).Nonempty := fun ⟨x, hx⟩ => by
        obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hx
        exact ⟨x, Finset.mem_inter.2 ⟨h2, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h3)⟩⟩
      have h2 : (Te l ∩ insert z B).Nonempty → z ∉ Te l → (Te l ∩ B.erase z).Nonempty :=
        fun ⟨x, hx⟩ hz => by
          obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hx
          have hxz : x ≠ z := fun h => hz (h ▸ h3)
          exact ⟨x, Finset.mem_inter.2 ⟨h3, Finset.mem_erase.2
            ⟨hxz, (Finset.mem_insert.1 h4).resolve_left hxz⟩⟩⟩
      by_cases h3 : (Te l ∩ insert z B).Nonempty <;> by_cases h4 : (Te l ∩ B.erase z).Nonempty <;>
        by_cases h5 : z ∈ Te l <;> simp only [hPl, h3, h4, h5, true_and, ite_true, ite_false] <;>
        first | exact absurd (h1 h4) h3 | exact absurd (h2 h3 h5) h4 | norm_num
    refine ⟨av_mono fun l _ => ?_, av_mono fun l _ => (key l).2⟩
    refine le_trans ?_ (key l).1
    split_ifs <;> norm_num
  refine (hdev A u b s a (hit d m P Te) hu0 hu1 hs hb (fun z _ => ⟨ha0 z, hTb z⟩) hlip).trans ?_
  have hsum : ∑ z, a z ≤ N := by
    simp only [ha]
    rw [← av_sum]
    calc _ ≤ av d m (fun l => (N : ℝ) * if P l then (1 : ℝ) else 0) := by
          refine av_mono fun l hl => ?_
          by_cases hPl : P l
          · simp only [hPl, true_and, ite_true, mul_one]
            rw [Finset.sum_boole, ← hT l hl hPl]
            refine Nat.cast_le.2 (Finset.card_le_card fun z hz => (Finset.mem_filter.1 hz).2)
          · simp [hPl]
      _ ≤ N := by
          rw [av_mul_left]
          exact mul_le_of_le_one_right (Nat.cast_nonneg N) hP
  have hsq : ∑ z ∈ A, a z ^ 2 ≤ b * N := by
    calc _ ≤ ∑ z ∈ A, b * a z := Finset.sum_le_sum fun z _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hTb z) (ha0 z)
      _ ≤ ∑ z, b * a z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun z _ _ => mul_nonneg hb.le (ha0 z)
      _ ≤ b * N := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hb.le
  have hden : 0 < u * ∑ z ∈ A, a z ^ 2 + b * s :=
    add_pos_of_nonneg_of_pos (mul_nonneg hu0 (Finset.sum_nonneg fun z _ => sq_nonneg _))
      (mul_pos hb hs)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) hden
    (add_le_add_left (mul_le_mul_of_nonneg_left hsq hu0) _)

end CriticalMixing.HardCoreUpper.High
