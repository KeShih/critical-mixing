import CriticalMixing.HardCore.Upper.Recursion.Message

/-!
# Two recursions on the same slots

`treeComparison : TreeComparison` is Lemma 4.2(i) together with (4.7). At a word below the top with `r`
levels left we compare the two values through two intermediate ones. The first replaces the values at bad
words (mean square contraction), the second also those at depth `k` (sup-norm contraction), and the rest
of the difference comes from the activities.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalMixing.HardCoreUpper.Recursion

/-- The second bound of `MessageContraction` for one constant `c`. -/
def SupBound (c : ℝ) : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (ι : Type) (s : Finset ι), s.card ≤ d →
    ∀ (l : ℝ) (q q' : ι → ℝ), 0 ≤ l → l ≤ lamC d → (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) →
      (∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) →
      ∀ M : ℝ, (∀ i ∈ s, |msg d (q i) - msg d (q' i)| ≤ M) → 0 ≤ M →
        (msg d (par l s q) - msg d (par l s q')) ^ 2 * (1 + c * M ^ 2) ≤ M ^ 2

theorem exists_supBound : ∃ c : ℝ, 0 < c ∧ SupBound c := by
  obtain ⟨c, hc, H⟩ := messageContraction
  exact ⟨c, hc, fun d hd ι s hs l q q' h1 h2 h3 h4 => (H d hd ι s hs l q q' h1 h2 h3 h4).2⟩

section

variable {ι : Type} {d : ℕ} {s : Finset ι} {l : ℝ} {q q' : ι → ℝ} {c : ℝ}

/-- One step raises the reciprocal of the square by at least `c`. -/
theorem SupBound.step (H : SupBound c) (hd : 2 ≤ d) (hs : s.card ≤ d) (hl : 0 ≤ l)
    (hl' : l ≤ lamC d) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d)
    (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) {A : ℝ} (hA : 0 < A)
    (h : ∀ i ∈ s, (msg d (q i) - msg d (q' i)) ^ 2 * A ≤ 1) :
    (msg d (par l s q) - msg d (par l s q')) ^ 2 * (A + c) ≤ 1 := by
  have := H d hd ι s hs l q q' hl hl' hq hq' √(1 / A)
    (fun i hi => Real.abs_le_sqrt (by rw [le_div_iff₀ hA]; exact h i hi)) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)] at this
  have h2 := mul_le_mul_of_nonneg_right this hA.le
  have e : (msg d (par l s q) - msg d (par l s q')) ^ 2 * (1 + c * (1 / A)) * A =
      (msg d (par l s q) - msg d (par l s q')) ^ 2 * (A + c) := by field_simp
  rw [e, one_div_mul_cancel hA.ne'] at h2
  exact h2

theorem SupBound.le (H : SupBound c) (hc : 0 < c) (hd : 2 ≤ d) (hs : s.card ≤ d) (hl : 0 ≤ l)
    (hl' : l ≤ lamC d) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d)
    (hq' : ∀ i ∈ s, 0 ≤ q' i ∧ q' i ≤ qMax d) {M : ℝ} (hM0 : 0 ≤ M)
    (h : ∀ i ∈ s, |msg d (q i) - msg d (q' i)| ≤ M) :
    |msg d (par l s q) - msg d (par l s q')| ≤ M := by
  have := H d hd ι s hs l q q' hl hl' hq hq' M h hM0
  refine abs_le_of_sq_le_sq (le_trans ?_ this) hM0
  exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem par_mem (hd : 2 ≤ d) (hl : 0 ≤ l) (hl' : l ≤ lamC d)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d) : 0 ≤ par l s q ∧ par l s q ≤ qMax d :=
  ⟨par_nonneg hl fun i hi => (hq i hi).2.trans (qMax_lt_one hd).le,
    par_le_qMax hl (hl'.trans (lamC_le_exp hd))
      fun i hi => ⟨(hq i hi).1, (hq i hi).2.trans (qMax_lt_one hd).le⟩⟩

/-- The cost of changing a local activity, including the case where both vanish. -/
theorem activity_cost (hd : 2 ≤ d) {l' γ : ℝ} (hγ : 0 ≤ γ) (hl : l ≤ Real.exp 1 * lamC d)
    (hl' : l' ≤ Real.exp 1 * lamC d) (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ qMax d)
    (h : (l = 0 ∧ l' = 0) ∨ (0 < l ∧ 0 < l' ∧ |Real.log l - Real.log l'| ≤ γ)) :
    |msg d (par l s q) - msg d (par l' s q)| ≤ 3 * γ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · rw [sub_self, abs_zero]; positivity
  · exact (msg_par_activity hd h1 hl h2 hl' hq).trans (by linarith)

end

section Tree

variable {ι : Type} {d : ℕ} {D : List ι → Finset ι} {l l' p p' : List ι → ℝ} {Bad : List ι → Prop}

theorem stopM_nonneg (d : ℕ) (D : List ι → Finset ι) (Bad : List ι → Prop) :
    ∀ (k : ℕ) (w : List ι), 0 ≤ stopM d D Bad k w
  | 0, w => by unfold stopM; split_ifs <;> norm_num
  | k + 1, w => by
      unfold stopM
      split_ifs
      · norm_num
      · exact div_nonneg (Finset.sum_nonneg fun i _ => stopM_nonneg d D Bad k _) (Nat.cast_nonneg d)

theorem tree_below {c : ℝ} (hc : 0 < c) (H : SupBound c) (hd : 2 ≤ d)
    (hD : ∀ w, w ≠ [] → (D w).card ≤ d) {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ w, 0 ≤ l w ∧ l w ≤ lamC d ∧ 0 ≤ l' w ∧ l' w ≤ lamC d)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ qMax d ∧ 0 ≤ p' w ∧ p' w ≤ qMax d)
    (hrec : ∀ w : List ι, w.length < k → (∀ w', w' <+: w → ¬Bad w') →
      p w = par (l w) (D w) (fun i => p (w ++ [i])) ∧
      p' w = par (l' w) (D w) (fun i => p' (w ++ [i])) ∧
      ((l w = 0 ∧ l' w = 0) ∨
        (0 < l w ∧ 0 < l' w ∧ |Real.log (l w) - Real.log (l' w)| ≤ γ))) :
    ∀ (r : ℕ) (w : List ι), w ≠ [] → w.length + r = k → (∀ w', w' <+: w → w' ≠ w → ¬Bad w') →
      ∃ α β : ℝ, (0 ≤ α ∧ α ≤ qMax d) ∧ (0 ≤ β ∧ β ≤ qMax d) ∧
        (msg d (p w) - msg d α) ^ 2 ≤ 11664 * stopM d D Bad r w ∧
        (msg d α - msg d β) ^ 2 * (1 / 11664 + c * r) ≤ 1 ∧
        |msg d β - msg d (p' w)| ≤ 3 * γ * r := by
  have hsq : ∀ x y : ℝ, 0 ≤ x ∧ x ≤ qMax d → 0 ≤ y ∧ y ≤ qMax d →
      (msg d x - msg d y) ^ 2 ≤ 11664 := fun x y hx hy => by
    rw [← sq_abs]
    calc _ ≤ (108 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_msg_sub_le hd hx hy) 2
      _ = 11664 := by norm_num
  have hp1 : ∀ w, 0 ≤ p w ∧ p w ≤ qMax d := fun w => ⟨(hp w).1, (hp w).2.1⟩
  have hp2 : ∀ w, 0 ≤ p' w ∧ p' w ≤ qMax d := fun w => (hp w).2.2
  intro r
  induction r with
  | zero =>
    intro w _ _ _
    refine ⟨p w, p' w, hp1 w, hp2 w, ?_, ?_, ?_⟩
    · rw [sub_self]
      have := stopM_nonneg d D Bad 0 w
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have := hsq _ _ (hp1 w) (hp2 w)
      simp only [CharP.cast_eq_zero, mul_zero, add_zero]
      linarith
    · simp
  | succ r ih =>
    intro w hw hlen hpre
    by_cases hB : Bad w
    · refine ⟨p' w, p' w, hp2 w, hp2 w, ?_, by simp, ?_⟩
      · rw [stopM, ite_eq_left hB, mul_one]
        exact hsq _ _ (hp1 w) (hp2 w)
      · rw [sub_self, abs_zero]; positivity
    have hgood : ∀ w', w' <+: w → ¬Bad w' := fun w' h' => by
      by_cases e : w' = w
      · rwa [e]
      · exact hpre w' h' e
    obtain ⟨e1, e2, hact⟩ := hrec w (by omega) hgood
    have hch : ∀ i, ∃ α β : ℝ, (0 ≤ α ∧ α ≤ qMax d) ∧ (0 ≤ β ∧ β ≤ qMax d) ∧
        (msg d (p (w ++ [i])) - msg d α) ^ 2 ≤ 11664 * stopM d D Bad r (w ++ [i]) ∧
        (msg d α - msg d β) ^ 2 * (1 / 11664 + c * r) ≤ 1 ∧
        |msg d β - msg d (p' (w ++ [i]))| ≤ 3 * γ * r := fun i =>
      ih (w ++ [i]) (by simp) (by simp; omega) fun w' h' hne =>
        hgood w' ((List.prefix_concat_iff.1 h').resolve_left hne)
    choose α β hα hβ h1 h2 h3 using hch
    have hs := hD w hw
    obtain ⟨hl1, hl2, hl3, hl4⟩ := hl w
    have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
    refine ⟨par (l w) (D w) α, par (l w) (D w) β, par_mem hd hl1 hl2 fun i _ => hα i,
      par_mem hd hl1 hl2 fun i _ => hβ i, ?_, ?_, ?_⟩
    · rw [e1, stopM, ite_eq_right hB]
      refine (msg_par_sq hd hs hl1 hl2 (fun i _ => hp1 _) fun i _ => hα i).trans ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h1 i) hd0.le
    · have := H.step hd hs hl1 hl2 (fun i _ => hα i) (fun i _ => hβ i)
        (A := 1 / 11664 + c * r) (by positivity) fun i _ => h2 i
      push_cast
      rwa [show (1 : ℝ) / 11664 + c * (r + 1) = 1 / 11664 + c * r + c by ring]
    · rw [e2]
      have a1 := H.le hc hd hs hl1 hl2 (fun i _ => hβ i) (fun i _ => hp2 (w ++ [i]))
        (M := 3 * γ * r) (by positivity) fun i _ => h3 i
      have a2 := activity_cost hd hγ (hl2.trans (lamC_le_exp hd)) (hl4.trans (lamC_le_exp hd))
        (fun i (_ : i ∈ D w) => hp2 (w ++ [i])) hact
      have a3 := abs_sub_le (msg d (par (l w) (D w) β))
        (msg d (par (l w) (D w) fun i => p' (w ++ [i])))
        (msg d (par (l' w) (D w) fun i => p' (w ++ [i])))
      push_cast
      linarith

end Tree

/-- Lemma 4.2(i) and (4.7). -/
theorem _root_.CriticalMixing.HardCoreUpper.treeComparison : TreeComparison := by
  obtain ⟨c, hc, H⟩ := exists_supBound
  set c' := min c (1 / 11664) with hc'
  have hc0 : 0 < c' := lt_min hc (by norm_num)
  have hc1 : c' ≤ c := min_le_left _ _
  have hc2 : c' ≤ 1 / 11664 := min_le_right _ _
  set B := 32 / √c' with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2800 + B, by positivity, ?_⟩
  intro d hd ι D hD0 hD l l' p p' Bad k γ hk hγ hl hp hrec
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 ≤ 1 / √(k : ℝ) := by positivity
  have hst := Real.sqrt_nonneg (stopM d D Bad k [])
  have hkγ : 0 ≤ k * γ := by positivity
  have hp1 : ∀ w, 0 ≤ p w ∧ p w ≤ qMax d := fun w => ⟨(hp w).1, (hp w).2.1⟩
  have hp2 : ∀ w, 0 ≤ p' w ∧ p' w ≤ qMax d := fun w => (hp w).2.2
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  by_cases hBad : Bad []
  · have h1 := abs_msg_sub_le hd (hp1 []) (hp2 [])
    have h2 : stopM d D Bad (r + 1) [] = 1 := by rw [stopM, ite_eq_left hBad]
    rw [h2, Real.sqrt_one]
    nlinarith
  obtain ⟨e1, e2, hact⟩ := hrec [] (by simp) fun w' h' => by rwa [List.prefix_nil.1 h']
  have hch : ∀ i, _ := fun i : ι => tree_below hc H hd hD hγ hl hp hrec r [i] (by simp)
    (by simp; omega) fun w' h' hne => by
      have h3 : w' <+: [] ++ [i] := h'
      rw [List.prefix_nil.1 ((List.prefix_concat_iff.1 h3).resolve_left hne)]
      exact hBad
  choose α β hα hβ h1 h2 h3 using hch
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hl []
  have hd0 : (0 : ℝ) < d := by linarith [two_le_cast hd]
  set u₀ := msg d (p [])
  set u₁ := msg d (par (l []) (D []) α)
  set u₂ := msg d (par (l []) (D []) β)
  set u₃ := msg d (par (l []) (D []) fun i => p' ([] ++ [i]))
  set u₄ := msg d (p' [])
  have a1 : |u₀ - u₁| ≤ 2800 * √(stopM d D Bad (r + 1) []) := by
    have h := msg_par_root hd hD0 hl1 hl2 (q := fun i => p ([] ++ [i])) (q' := α)
      (fun i _ => hp1 _) fun i _ => hα i
    rw [← e1] at h
    have h4 : (∑ i ∈ D [], (msg d (p ([] ++ [i])) - msg d (α i)) ^ 2) / d ≤
        11664 * stopM d D Bad (r + 1) [] := by
      rw [stopM, ite_eq_right hBad, ← mul_div_assoc, Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h1 i) hd0.le
    have h5 := stopM_nonneg d D Bad (r + 1) []
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt h5]
    change (u₀ - u₁) ^ 2 ≤ _ at h
    linarith
  have a2 : |u₁ - u₂| ≤ B * (1 / √((r + 1 : ℕ) : ℝ)) := by
    have hA : c' * ((r + 1 : ℕ) : ℝ) ≤ 1 / 11664 + c * r := by
      push_cast
      have : c' * r ≤ c * r := mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg r)
      linarith
    have hA0 : 0 < c' * ((r + 1 : ℕ) : ℝ) := by positivity
    have hM : ∀ i ∈ D [], |msg d (α i) - msg d (β i)| ≤ √(1 / (c' * ((r + 1 : ℕ) : ℝ))) :=
      fun i _ => Real.abs_le_sqrt (by
        rw [le_div_iff₀ hA0]
        exact (mul_le_mul_of_nonneg_left hA (sq_nonneg _)).trans (h2 i))
    refine (msg_par_root_sup hd hD0 hl1 hl2 (fun i _ => hα i) (fun i _ => hβ i) hM
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hc0.le, hB]
    field_simp
  have a3 : |u₂ - u₃| ≤ 32 * (3 * γ * r) :=
    msg_par_root_sup hd hD0 hl1 hl2 (fun i _ => hβ i) (fun i _ => hp2 _) (fun i _ => h3 i)
      (by positivity)
  have a4 : |u₃ - u₄| ≤ 3 * γ := by
    simp only [u₃, u₄]
    rw [e2]
    exact activity_cost hd hγ (hl2.trans (lamC_le_exp hd)) (hl4.trans (lamC_le_exp hd))
      (fun i _ => hp2 _) hact
  have b1 := abs_sub_le u₀ u₁ u₄
  have b2 := abs_sub_le u₁ u₂ u₄
  have b3 := abs_sub_le u₂ u₃ u₄
  have c1 : 0 ≤ B * √(stopM d D Bad (r + 1) []) := mul_nonneg hB0.le hst
  have c2 : 0 ≤ B * (((r + 1 : ℕ) : ℝ) * γ) := mul_nonneg hB0.le hkγ
  have c3 : 32 * (3 * γ * r) + 3 * γ ≤ 2800 * (((r + 1 : ℕ) : ℝ) * γ) := by
    push_cast
    have : 0 ≤ γ * r := mul_nonneg hγ (Nat.cast_nonneg r)
    nlinarith
  change |u₀ - u₄| ≤ _
  nlinarith

end CriticalMixing.HardCoreUpper.Recursion
