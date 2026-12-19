import CriticalMixing.Ising.Upper.Influence.Bernstein

/-!
# Expectations of products over distinct labels

* `coinE_prod`: the mean of a product of one factor for each site.
* `coinE_labels`: a set `A` is empty and there is one factor `K i` for each chosen label `ℓ i`, with distinct labels
  off `A`.
* `coinE_one_pin`, `coinE_two_pins`: one or two chosen labels.
* `prod_le_prod_add`, `one_sub_sum_le_prod'`: comparison of products of numbers in `[0, 1]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type*} [DecidableEq V]

theorem coinE_congr {u : ℝ} {A : Finset V} {f g : Finset V → ℝ} (h : ∀ B ⊆ A, f B = g B) :
    coinE u A f = coinE u A g :=
  Finset.sum_congr rfl fun B hB => by rw [h B (mem_powerset.1 hB)]

theorem coinE_sum {ι : Type*} (u : ℝ) (A : Finset V) (s : Finset ι) (f : ι → Finset V → ℝ) :
    coinE u A (fun B => ∑ i ∈ s, f i B) = ∑ i ∈ s, coinE u A (f i) := by
  unfold coinE; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

theorem coinE_prod_self (u : ℝ) (A : Finset V) (f g : V → ℝ) :
    coinE u A (fun B => ∏ v ∈ A, if v ∈ B then f v else g v) = ∏ v ∈ A, (u * f v + (1 - u) * g v) := by
  induction A using Finset.induction_on with
  | empty => simp [coinE, coin]
  | insert z A hz ih =>
    rw [coinE_insert hz, Finset.prod_insert hz, ← ih, ← coinE_const_mul]
    refine coinE_congr fun B hB => ?_
    have hzB : z ∉ B := fun h => hz (hB h)
    rw [Finset.prod_insert hz, Finset.prod_insert hz, ite_eq_right hzB, ite_eq_left (mem_insert_self z B)]
    have : ∏ v ∈ A, (if v ∈ insert z B then f v else g v) = ∏ v ∈ A, if v ∈ B then f v else g v := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvz : v ≠ z := fun h => hz (h ▸ hv)
      simp [hvz]
    rw [this]; ring

variable [Fintype V]

theorem coinE_prod (u : ℝ) (T : Finset V) (f g : V → ℝ) :
    coinE u univ (fun S => ∏ v ∈ T, if v ∈ S then f v else g v) =
      ∏ v ∈ T, (u * f v + (1 - u) * g v) := by
  have h := coinE_prod_self u univ (fun v => if v ∈ T then f v else 1) fun v => if v ∈ T then g v else 1
  have e1 : ∀ F : V → ℝ, ∏ v, (if v ∈ T then F v else 1) = ∏ v ∈ T, F v := fun F => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [← e1 fun v => u * f v + (1 - u) * g v]
  refine Eq.trans (coinE_congr fun S _ => ?_) (h.trans ?_)
  · rw [← e1 fun v => if v ∈ S then f v else g v]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  · refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs <;> ring

/-- The indicator that no site of `A` is chosen. -/
def free (A S : Finset V) : ℝ := if Disjoint A S then 1 else 0

theorem free_eq_prod (A S : Finset V) : free A S = ∏ v ∈ A, if v ∈ S then (0 : ℝ) else 1 := by
  unfold free
  split_ifs with h
  · exact (Finset.prod_eq_one fun v hv => ite_eq_right (Finset.disjoint_left.1 h hv)).symm
  · obtain ⟨v, hv, hS⟩ := Finset.not_disjoint_iff.1 h
    symm
    exact Finset.prod_eq_zero hv (ite_eq_left hS)

theorem free_nonneg (A S : Finset V) : 0 ≤ free A S := by unfold free; split_ifs <;> norm_num

theorem coinE_free (u : ℝ) (A : Finset V) : coinE u univ (free A) = (1 - u) ^ A.card := by
  have h := coinE_prod u A (fun _ => 0) fun _ => 1
  simp only [mul_zero, mul_one, zero_add, Finset.prod_const] at h
  rw [← h]
  exact coinE_congr fun S _ => free_eq_prod A S

/-- **Independence of distinct labels.** -/
theorem coinE_labels {ι : Type*} [DecidableEq ι] (u : ℝ) (A : Finset V) (I : Finset ι) (ℓ : ι → V)
    (K : ι → ℝ) (hinj : Set.InjOn ℓ I) (hA : ∀ i ∈ I, ℓ i ∉ A) :
    coinE u univ (fun S => free A S * ∏ i ∈ I, if ℓ i ∈ S then K i else 1) =
      (1 - u) ^ A.card * ∏ i ∈ I, (1 - u * (1 - K i)) := by
  set K' : V → ℝ := fun v => ∏ i ∈ I with ℓ i = v, K i with hK'
  have hK : ∀ i ∈ I, K' (ℓ i) = K i := fun i hi => by
    have : I.filter (fun j => ℓ j = ℓ i) = {i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => hinj h.1 hi h.2, ?_⟩
      rintro rfl
      exact ⟨hi, rfl⟩
    rw [hK']; simp only [this, Finset.prod_singleton]
  have hdis : Disjoint A (I.image ℓ) := by
    rw [Finset.disjoint_right]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact hA i hi
  have h := coinE_prod u (A ∪ I.image ℓ) (fun v => if v ∈ A then 0 else K' v) fun _ => 1
  rw [Finset.prod_union hdis, Finset.prod_image hinj] at h
  have e1 : ∏ v ∈ A, (u * (if v ∈ A then 0 else K' v) + (1 - u) * 1) = (1 - u) ^ A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left hv]; ring
  have e2 : ∏ i ∈ I, (u * (if ℓ i ∈ A then 0 else K' (ℓ i)) + (1 - u) * 1) =
      ∏ i ∈ I, (1 - u * (1 - K i)) :=
    Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (hA i hi), hK i hi]; ring
  rw [e1, e2] at h
  rw [← h]
  refine coinE_congr fun S _ => ?_
  rw [Finset.prod_union hdis, Finset.prod_image hinj, free_eq_prod]
  congr 1
  · exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left hv]
  · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (hA i hi), hK i hi]

/-- The indicator that a site is chosen. -/
def pin (z : V) (S : Finset V) : ℝ := if z ∈ S then 1 else 0

theorem pin_nonneg (z : V) (S : Finset V) : 0 ≤ pin z S := by unfold pin; split_ifs <;> norm_num

theorem pin_le_one (z : V) (S : Finset V) : pin z S ≤ 1 := by unfold pin; split_ifs <;> norm_num

theorem coinE_chosen (u : ℝ) (A B : Finset V) (h : Disjoint A B) :
    coinE u univ (fun S => free A S * ∏ v ∈ B, pin v S) = (1 - u) ^ A.card * u ^ B.card := by
  have h1 := coinE_prod u (A ∪ B) (fun v => if v ∈ A then 0 else 1) fun v => if v ∈ A then 1 else 0
  rw [Finset.prod_union h] at h1
  have e1 : ∏ v ∈ A, (u * (if v ∈ A then 0 else 1) + (1 - u) * (if v ∈ A then 1 else 0)) =
      (1 - u) ^ A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left hv, ite_eq_left hv]; ring
  have e2 : ∏ v ∈ B, (u * (if v ∈ A then 0 else 1) + (1 - u) * (if v ∈ A then 1 else 0)) =
      u ^ B.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun v hv => ?_
    have := Finset.disjoint_right.1 h hv
    rw [ite_eq_right this, ite_eq_right this]; ring
  rw [e1, e2] at h1
  rw [← h1]
  refine coinE_congr fun S _ => ?_
  rw [Finset.prod_union h, free_eq_prod]
  congr 1
  · exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left hv, ite_eq_left hv]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have := Finset.disjoint_right.1 h hv
    rw [ite_eq_right this, ite_eq_right this]; rfl

theorem coinE_pin (u : ℝ) (z : V) : coinE u univ (pin z) = u := by
  have h := coinE_chosen u (∅ : Finset V) {z} (Finset.disjoint_empty_left _)
  simpa [free] using h

theorem coinE_one_pin (u : ℝ) {A : Finset V} {z : V} (hz : z ∉ A) :
    coinE u univ (fun S => free A S * pin z S) = (1 - u) ^ A.card * u := by
  have h := coinE_chosen u A {z} (Finset.disjoint_singleton_right.2 hz)
  simpa using h

theorem coinE_two_pins {u : ℝ} (_h0 : 0 ≤ u) (h1 : u ≤ 1) {A : Finset V} {z w : V} (hz : z ∉ A)
    (hzw : w ≠ z) : coinE u univ (fun S => free A S * pin z S * pin w S) ≤ (1 - u) ^ A.card * u ^ 2 := by
  by_cases hw : w ∈ A
  · have : coinE u univ (fun S => free A S * pin z S * pin w S) = 0 := by
      rw [← coinE_const u (0 : ℝ) (univ : Finset V)]
      refine coinE_congr fun S _ => ?_
      unfold free pin
      by_cases h : w ∈ S
      · rw [ite_eq_right (Finset.not_disjoint_iff.2 ⟨w, hw, h⟩)]; ring
      · rw [ite_eq_right h]; ring
    rw [this]
    exact mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg u)
  · have h := coinE_chosen u A {z, w} (by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]; exact ⟨hz, hw⟩)
    rw [Finset.card_pair hzw.symm] at h
    refine le_of_eq (Eq.trans (coinE_congr fun S _ => ?_) h)
    rw [Finset.prod_pair hzw.symm, mul_assoc]

/-! ### Products of numbers in `[0, 1]` -/

omit [DecidableEq V] [Fintype V] in
theorem prod_le_prod_add {ι : Type*} (s : Finset ι) (a b e : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) (he : ∀ i ∈ s, 0 ≤ e i) (h : ∀ i ∈ s, a i ≤ b i + e i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i + ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
      (fun i hi => he i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨a0, a1⟩ := ha j (mem_insert_self _ _)
    obtain ⟨b0, b1⟩ := hb j (mem_insert_self _ _)
    have e0 := he j (mem_insert_self _ _)
    have hj' := h j (mem_insert_self _ _)
    have p0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi => (ha i (mem_insert_of_mem hi)).1
    have p1 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i hi => (ha i (mem_insert_of_mem hi)).1)
      fun i hi => (ha i (mem_insert_of_mem hi)).2
    have s0 : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg fun i hi => he i (mem_insert_of_mem hi)
    calc a j * ∏ i ∈ s, a i ≤ (b j + e j) * ∏ i ∈ s, a i := mul_le_mul_of_nonneg_right hj' p0
      _ = b j * ∏ i ∈ s, a i + e j * ∏ i ∈ s, a i := by ring
      _ ≤ b j * (∏ i ∈ s, b i + ∑ i ∈ s, e i) + e j * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 b0) (mul_le_mul_of_nonneg_left p1 e0)
      _ ≤ _ := by nlinarith

omit [DecidableEq V] [Fintype V] in
theorem abs_prod_sub_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  have h1 := prod_le_prod_add s a b (fun i => |a i - b i|) ha hb (fun _ _ => abs_nonneg _)
    fun i _ => by linarith [le_abs_self (a i - b i)]
  have h2 := prod_le_prod_add s b a (fun i => |a i - b i|) hb ha (fun _ _ => abs_nonneg _)
    fun i _ => by linarith [neg_abs_le (a i - b i)]
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq V] [Fintype V] in
theorem one_sub_sum_le_prod' {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, (1 - a i) ≤ ∏ i ∈ s, a i := by
  have h := prod_le_prod_add s (fun _ => 1) a (fun i => 1 - a i) (fun _ _ => ⟨zero_le_one, le_rfl⟩) ha
    (fun i hi => by linarith [(ha i hi).2]) fun i _ => by linarith
  rw [Finset.prod_const_one] at h
  linarith

end CriticalMixing.IsingUpper.Influence
