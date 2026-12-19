import CriticalMixing.Shared.Induced

/-!
# The first moment of the length of induced paths: conclusion

`mean_prob_ge`: averaged over the hot set, an induced path with `j` edges has probability at least
`(d / 729) / d ^ j` at every meeting index. `inducedPathMoment` follows with the constant `2917`.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.Shared

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The probability that none of at most `2 d` vertices is hot. -/
lemma cold_ge (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ 2 * d) :
    1 / 9 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ k := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 < (d : ℝ) / ((d : ℝ) + 1) := by positivity
  have h1 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : (((d : ℝ) + 1) / d) ^ d ≤ 3 := by
    have e : ((d : ℝ) + 1) / d ≤ Real.exp (1 / d) := by
      have := Real.add_one_le_exp (1 / (d : ℝ))
      rwa [show 1 / (d : ℝ) + 1 = ((d : ℝ) + 1) / d by field_simp; ring] at this
    calc (((d : ℝ) + 1) / d) ^ d ≤ Real.exp (1 / d) ^ d := by gcongr
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : 1 / 3 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
    have e : (d : ℝ) / ((d : ℝ) + 1) = (((d : ℝ) + 1) / d)⁻¹ := by rw [inv_div]
    rw [e, inv_pow, one_div]
    exact inv_anti₀ (by positivity) h2
  calc (1 : ℝ) / 9 = (1 / 3) ^ 2 := by norm_num
    _ ≤ (((d : ℝ) / ((d : ℝ) + 1)) ^ d) ^ 2 := by gcongr
    _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_of_le_one h0.le h1 hk

lemma rivals_card_le (hG : ∀ v, G.degree v ≤ d + 1) {c : ℕ → V} {j p : ℕ} (hc : PathCtx G c j)
    (hp : 1 ≤ p) (hpj : p < j) : (rivals G c j p).card ≤ 2 * d := by
  have key : ∀ v, G.Adj v (c p) → ((G.neighborFinset v).erase (c p)).card ≤ d := by
    intro v hv
    rw [Finset.card_erase_of_mem (by simpa using hv), G.card_neighborFinset_eq_degree]
    have := hG v
    omega
  have hsub : rivals G c j p ⊆ (G.neighborFinset (c (p - 1))).erase (c p) ∪
      (G.neighborFinset (c (p + 1))).erase (c p) := by
    intro v hv
    obtain ⟨hv, hk⟩ := Finset.mem_filter.1 hv
    have hne : v ≠ c p := (hk p hpj.le).symm
    rcases Finset.mem_union.1 hv with hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hv⟩)
  have h1 := key (c (p - 1)) (by
    have := hc.adj (p - 1) (by omega)
    rwa [Nat.sub_add_cancel hp] at this)
  have h2 := key (c (p + 1)) (hc.adj p hpj).symm
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

section Mean

variable {S : V → Finset V} (hS : ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1)
  {c : ℕ → V} {j p i : ℕ}

include hS

/-- The mean of each lower bound. -/
lemma mean_lowBound_ge (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hc : PathCtx G c j)
    (hp : 1 ≤ p) (hpj : p < j) (hi : i ≤ j) :
    1 / (d : ℝ) * (endLoss j i * if i = p then 1 / 324 else 1) ≤
      ∑ h, setLaw (hotLaw d) h * lowBound G d S c j p i h := by
  have hd' : (0 : ℝ) < d := by positivity
  by_cases hip : i = p
  · subst hip
    simp only [lowBound, ite_true]
    have hw : c i ∉ rivals G c j i := fun hm => (Finset.mem_filter.1 hm).2 i hpj.le rfl
    have e : ∑ h, setLaw (hotLaw d) h *
        (1 / 24 * (if h (c i) = true ∧ ∀ v ∈ rivals G c j i, h v = false then (1 : ℝ) else 0)) =
        1 / 24 * (1 / ((d : ℝ) + 1) * (d / ((d : ℝ) + 1)) ^ (rivals G c j i).card) := by
      rw [← mean_only_hot d hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [e, endLoss_mid (by omega) (by omega)]
    have h1 := cold_ge (by omega : 1 ≤ d) (rivals_card_le hG hc hp hpj)
    have h2 := first_le hd
    calc 1 / (d : ℝ) * (1 * (1 / 324)) = 1 / 24 * (1 / (d : ℝ) * (2 / 3) * (1 / 9)) := by ring
      _ ≤ _ := by gcongr
  · simp only [lowBound, ite_eq_right hip, mul_one]
    have hm : 1 / (d : ℝ) * endLoss j i ≤ ∑ h, setLaw (hotLaw d) h * hotProb G S c p i h := by
      refine le_trans ?_ (mean_unif_cand_ge (hS _).1 (tgt_mem hc hp hpj hi hip))
      by_cases he : i = 0 ∨ i = j
      · rw [endLoss_end (by omega) he, hc.arr_end hp hpj he,
          Finset.erase_eq_of_notMem (hS _).2.1, (hS _).2.2]
        push_cast
        exact first_le hd
      · push Not at he
        rw [endLoss_mid he.1 he.2, mul_one, Finset.card_erase_of_mem
          ((hS _).1 (by simpa using hc.adj_arr hi hip he.1 he.2)), (hS _).2.2, Nat.add_sub_cancel]
    have e : ∑ h, setLaw (hotLaw d) h *
        (1 / 2 * (1 / (d : ℝ) * endLoss j i) + 1 / 2 * hotProb G S c p i h) =
        1 / 2 * (1 / (d : ℝ) * endLoss j i) +
          1 / 2 * ∑ h, setLaw (hotLaw d) h * hotProb G S c p i h := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_setLaw (sum_hotLaw d), one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [e]
    linarith

/-- The averaged meeting probability of an induced path. -/
lemma mean_prob_ge (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) (hc : PathCtx G c j)
    (hn : NoChord G c j) (hp : 1 ≤ p) (hpj : p < j) :
    (d : ℝ) / 729 / (d : ℝ) ^ j ≤ ∑ h, setLaw (hotLaw d) h *
      prob mixNext (fun v => mixLaw d (S v) (G.neighborFinset v) h) c j p := by
  have hd' : (0 : ℝ) < d := by positivity
  have m1 : p - 1 ∈ range (j + 1) := by simp; omega
  have m2 : p + 1 ∈ (range (j + 1)).erase (p - 1) := by simp; omega
  have m3 : p ∈ restIdx j p := by simp [restIdx]; omega
  have hcard : (restIdx j p).card = j - 1 := by
    rw [restIdx, Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, Finset.card_range]
    omega
  have hle : ∀ i, endLoss j i ≤ 1 := fun i => by unfold endLoss; split_ifs <;> norm_num
  have hloss : 4 / 9 ≤ ∏ i ∈ restIdx j p, endLoss j i := by
    have h := prod_endLoss j
    rw [← Finset.mul_prod_erase _ _ m1, ← Finset.mul_prod_erase _ _ m2] at h
    change endLoss j (p - 1) * (endLoss j (p + 1) * ∏ i ∈ restIdx j p, endLoss j i) = _ at h
    have hP : 0 ≤ ∏ i ∈ restIdx j p, endLoss j i :=
      Finset.prod_nonneg fun i _ => (endLoss_pos j i).le
    have h1 : endLoss j (p + 1) * ∏ i ∈ restIdx j p, endLoss j i ≤
        ∏ i ∈ restIdx j p, endLoss j i := mul_le_of_le_one_left hP (hle _)
    have h2 : endLoss j (p - 1) * (endLoss j (p + 1) * ∏ i ∈ restIdx j p, endLoss j i) ≤
        endLoss j (p + 1) * ∏ i ∈ restIdx j p, endLoss j i :=
      mul_le_of_le_one_left (mul_nonneg (endLoss_pos j _).le hP) (hle _)
    linarith
  have hrest : ∀ i ∈ restIdx j p, i ≤ j := fun i hi => by
    simp only [restIdx, Finset.mem_erase, Finset.mem_range] at hi; omega
  calc (d : ℝ) / 729 / (d : ℝ) ^ j = (1 / (d : ℝ)) ^ (j - 1) * (4 / 9 * (1 / 324)) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, div_pow, one_pow, pow_succ]
        field_simp
        norm_num
    _ ≤ (1 / (d : ℝ)) ^ (j - 1) * ((∏ i ∈ restIdx j p, endLoss j i) * (1 / 324)) := by gcongr
    _ = ∏ i ∈ restIdx j p, 1 / (d : ℝ) * (endLoss j i * if i = p then 1 / 324 else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard,
          Finset.prod_ite_eq', ite_eq_left m3]
    _ ≤ ∏ i ∈ restIdx j p, ∑ h, setLaw (hotLaw d) h * lowBound G d S c j p i h := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i hi =>
          mean_lowBound_ge hS hd hG hc hp hpj (hrest i hi)
        have := (endLoss_pos j i).le
        split_ifs <;> positivity
    _ ≤ ∑ h, setLaw (hotLaw d) h * ∏ i ∈ restIdx j p, lowBound G d S c j p i h := by
        refine harris (hotLaw_nonneg d) (sum_hotLaw d) (fun v => decide (∃ k ≤ j, c k = v)) _ _
          (fun i _ h => lowBound_nonneg h) fun i hi h h' h1 h2 => ?_
        refine lowBound_mono hS hc hn hp hpj (hrest i hi) (fun k hk => h1 _ ?_) fun v hv => h2 v ?_
        · simpa using ⟨k, hk, rfl⟩
        · simpa using hv
    _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (prod_lowBound_le hS hd hc hn hp hpj h) (setLaw_nonneg (hotLaw_nonneg d) h)

end Mean

lemma noChord_of_isInduced {x z : V} {j : ℕ} {l : List V} (hl : l ∈ simplePaths G x z j)
    (h : IsInduced G l) : NoChord G (pathFun z l) j := by
  have h5 := (mem_simplePaths.1 hl).2.2.2.2
  intro a b hb hab
  rw [Joins.pathFun_eq z l (by omega), Joins.pathFun_eq z l (by omega)]
  exact h a b (by omega) hab

omit [Fintype V] in
lemma isInduced_map {W : Type} {H : SimpleGraph W} {f : V → W}
    (hadj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) (l : List V) (h : IsInduced G l) :
    IsInduced H (l.map f) := by
  intro a b hb hab
  have hb' : b < l.length := by simpa using hb
  rw [List.getElem_map, List.getElem_map, hadj]
  exact h a b hb' hab

omit [Fintype V] in
/-- An average of sums that are at most `2`. -/
lemma average_le {Ω : Type} [Fintype Ω] {m : Ω → ℝ} (h0 : ∀ h, 0 ≤ m h) (h1 : ∑ h, m h = 1)
    (P : Finset (List V)) (I : List V → Finset ℕ) (f : Ω → List V → ℕ → ℝ)
    (hf : ∀ h, ∑ l ∈ P, ∑ p ∈ I l, f h l p ≤ 2) :
    ∑ l ∈ P, ∑ p ∈ I l, ∑ h, m h * f h l p ≤ 2 := by
  have e : ∑ l ∈ P, ∑ p ∈ I l, ∑ h, m h * f h l p = ∑ h, m h * ∑ l ∈ P, ∑ p ∈ I l, f h l p := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := univ)]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  rw [e]
  calc ∑ h, m h * ∑ l ∈ P, ∑ p ∈ I l, f h l p ≤ ∑ h, m h * 2 :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hf h) (h0 h)
    _ = 2 := by rw [← Finset.sum_mul, h1, one_mul]

/-- The meeting probability of the path `l` at index `p`, averaged over the hot set. -/
def meanProb (G : SimpleGraph V) (d : ℕ) (S : V → Finset V) (z : V) (l : List V) (p : ℕ) : ℝ :=
  ∑ h, setLaw (hotLaw d) h *
    prob mixNext (fun v => mixLaw d (S v) (G.neighborFinset v) h) (pathFun z l) (l.length - 1) p

section Bounds

variable {S : V → Finset V} (hS : ∀ v, G.neighborFinset v ⊆ S v ∧ v ∉ S v ∧ (S v).card = d + 1)

include hS

lemma sum_meanProb_le (hd : 2 ≤ d) (x z : V) (P : Finset (List V)) (hP : ∀ l ∈ P, Joins x z l) :
    ∑ l ∈ P, ∑ p ∈ Ico 1 (l.length - 1), meanProb G d S z l p ≤ 2 := by
  unfold meanProb
  refine average_le (setLaw_nonneg (hotLaw_nonneg d)) (sum_setLaw (sum_hotLaw d)) P
    (fun l => Ico 1 (l.length - 1)) (fun h l p =>
      prob mixNext (fun v => mixLaw d (S v) (G.neighborFinset v) h) (pathFun z l) (l.length - 1) p)
    fun h => ?_
  exact sum_prob_le_two mixNext (fun v => mixLaw d (S v) (G.neighborFinset v) h)
    (fun _ _ => mixLaw_nonneg h _) (fun v => sum_mixLaw hd (hS v).2.2 h) x z P hP

lemma meanProb_ge (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {x z : V} {j : ℕ} {l : List V}
    (hl : l ∈ simplePaths G x z j) (hQ : IsInduced G l) {p : ℕ} (hp : 1 ≤ p) (hpj : p < j) :
    (d : ℝ) / 729 / (d : ℝ) ^ j ≤ meanProb G d S z l p := by
  have h5 := (mem_simplePaths.1 hl).2.2.2.2
  unfold meanProb
  rw [h5, Nat.add_sub_cancel]
  exact mean_prob_ge hS hd hG (pathCtx_of_mem hl) (noChord_of_isInduced hl hQ) hp hpj

end Bounds

lemma induced_moment_large (hd : 2 ≤ d) (hV : d + 2 ≤ Fintype.card V)
    (hG : ∀ v, G.degree v ≤ d + 1) (x z : V) (M : ℕ) :
    ∑ j ∈ range M, (j : ℝ) * ((simplePaths G x z j).filter (IsInduced G)).card / (d : ℝ) ^ j ≤
      2917 / d := by
  have hd' : (0 : ℝ) < d := by positivity
  obtain ⟨S, hS⟩ := exists_slots hV hG
  have hκ : (0 : ℝ) < (d : ℝ) / 729 := by positivity
  have h := moment_of_prob (G := G) (by omega : 1 ≤ d) x z (IsInduced G) (meanProb G d S z) hκ
    (sum_meanProb_le hS hd x z)
    (fun j l hl hQ p hp hpj => meanProb_ge hS hd hG hl hQ hp hpj) M
  have e : 4 / ((d : ℝ) / 729) + 1 / d = 2917 / d := by
    rw [div_div_eq_mul_div, ← add_div]; norm_num
  exact e ▸ h

/-- **Lemma 4.3 of the hard-core paper, induced paths.** -/
theorem inducedPathMoment : InducedPathMoment := by
  refine ⟨2917, by norm_num, fun V _ G d hd hG x z => ?_⟩
  obtain ⟨W, _, H, f, hf, hadj, hH, hW, -⟩ := exists_large G d hG
  refine le_trans (Finset.sum_le_sum fun j _ => ?_)
    (induced_moment_large hd hW hH (f x) (f z) (Fintype.card V))
  have := card_simplePaths_le_of_embedding hf hadj x z j (Q := IsInduced G) (Q' := IsInduced H)
    (isInduced_map hadj)
  gcongr

end CriticalMixing.Shared
