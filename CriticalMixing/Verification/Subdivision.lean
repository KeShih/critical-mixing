import CriticalMixing.Core.Chain

/-! A connected regular component can be enlarged by subdivisions of a single edge. -/
noncomputable section
open Finset
open scoped Classical

namespace MixingAudit.Join

variable {V : Type}

def Closed (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃i j⦄, i ∈ S → G.Adj i j → j ∈ S

def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ c : V → Bool, (∀ i j, i ∈ S → j ∈ S → G.Adj i j → c i = c j) →
    ∀ i ∈ S, ∀ j ∈ S, c i = c j

def OnSet (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun i h => G.loopless.irrefl i h.1⟩

def splitEdge (G : SimpleGraph V) (a b t : V) : SimpleGraph V where
  Adj i j := (G.Adj i j ∧ (i ≠ a ∨ j ≠ b) ∧ (j ≠ a ∨ i ≠ b)) ∨
    (i = t ∧ j ≠ t ∧ (j = a ∨ j = b)) ∨ (j = t ∧ i ≠ t ∧ (i = a ∨ i = b))
  symm := ⟨by
    rintro i j (⟨h, u, v⟩|h|h)
    · exact Or.inl ⟨h.symm, v, u⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    rintro i (h|h|h)
    · exact G.loopless.irrefl i h.1
    · exact h.2.1 h.1
    · exact h.2.1 h.1⟩

variable [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S : Finset V} {a b t : V} {Δ : ℕ}

omit [DecidableEq V] in
lemma deg_congr {K : SimpleGraph V} (i : V) (h : ∀ j, G.Adj i j ↔ K.Adj i j) :
    G.degree i = K.degree i := by
  have he : G.neighborFinset i = K.neighborFinset i := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, h]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, he]

lemma change_degree {K : SimpleGraph V} {i j : V} (hj : G.Adj i j) (ht : ¬ G.Adj i t)
    (h : ∀ k, K.Adj i k ↔ (G.Adj i k ∧ k ≠ j) ∨ k = t) :
    K.degree i = G.degree i := by
  have he : K.neighborFinset i = insert t ((G.neighborFinset i).erase j) := by
    ext k
    simp only [SimpleGraph.mem_neighborFinset, h, mem_insert, mem_erase]
    tauto
  have hh : t ∉ (G.neighborFinset i).erase j := by
    simp only [mem_erase, SimpleGraph.mem_neighborFinset, ht, and_false, not_false_eq_true]
  have hj' : j ∈ G.neighborFinset i := by rwa [SimpleGraph.mem_neighborFinset]
  have hpos := card_pos.mpr ⟨j, hj'⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, he,
    card_insert_of_notMem hh, card_erase_of_mem hj']
  omega

omit [Fintype V] [DecidableEq V] in
lemma split_outside {i : V} (ha : i ≠ a) (hb : i ≠ b) (ht : i ≠ t) (j : V) :
    (splitEdge G a b t).Adj i j ↔ G.Adj i j := by simp [splitEdge, ha, hb, ht]

omit [Fintype V] in
lemma split_linked (hs : Linked G S) (ha : a ∈ S) (hb : b ∈ S) (ht : t ∉ S) :
    Linked (splitEdge G a b t) (insert t S) := by
  intro c hc
  have hat : a ≠ t := by rintro rfl; contradiction
  have hbt : b ≠ t := by rintro rfl; contradiction
  have hta : c t = c a := hc _ _ (mem_insert_self _ _) (mem_insert_of_mem ha)
    (Or.inr (Or.inl ⟨rfl, hat, Or.inl rfl⟩))
  have htb : c t = c b := hc _ _ (mem_insert_self _ _) (mem_insert_of_mem hb)
    (Or.inr (Or.inl ⟨rfl, hbt, Or.inr rfl⟩))
  have horig : ∀ i j, i ∈ S → j ∈ S → G.Adj i j → c i = c j := by
    intro i j hi hj hij
    by_cases h : (i ≠ a ∨ j ≠ b) ∧ (j ≠ a ∨ i ≠ b)
    · exact hc _ _ (mem_insert_of_mem hi) (mem_insert_of_mem hj) (Or.inl ⟨hij, h⟩)
    push Not at h
    by_cases h1 : i = a ∧ j = b
    · rw [h1.1, h1.2, ← hta, ← htb]
    have h2 : j = a ∧ i = b := by tauto
    rw [h2.1, h2.2, ← hta, ← htb]
  have toT (i : V) (hi : i ∈ insert t S) : c i = c t := by
    rcases mem_insert.mp hi with rfl | hi
    · rfl
    · exact (hs c horig i hi a ha).trans hta.symm
  exact fun i hi j hj => (toT i hi).trans (toT j hj).symm

lemma split_degrees (hab : G.Adj a b) (hi : ∀ v, ¬ G.Adj t v)
    (hat : a ≠ t) (hbt : b ≠ t) :
    (splitEdge G a b t).degree t = 2 ∧
    ∀ v, v ≠ t → (splitEdge G a b t).degree v = G.degree v := by
  have hne := hab.ne
  constructor
  · have e : (splitEdge G a b t).neighborFinset t = {a,b} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [splitEdge, hi, mem_insert, mem_singleton]
      by_cases hv : v = t
      · subst v
        simp [Ne.symm hat, Ne.symm hbt]
      · simp [hv]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, e]
    simp [hne]
  intro v hv
  by_cases ha : v = a
  · subst v
    apply change_degree hab (fun z => hi _ z.symm)
    intro k
    simp [splitEdge, hne, hat]
  by_cases hb : v = b
  · subst v
    apply change_degree hab.symm (fun z => hi _ z.symm)
    intro k
    simp [splitEdge, Ne.symm hne, hbt]
  exact deg_congr v (split_outside ha hb hv)

def Quiet (G : SimpleGraph V) (S : Finset V) : Prop := ∀ i, i ∉ S → ∀ j, ¬ G.Adj i j

theorem grow {T : Finset V} (hΔ : 3 ≤ Δ) (hs : Linked G S) (hq : Quiet G S)
    (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b)
    (hdeg : G.maxDegree = Δ) (hT : T ⊆ S) (haT : a ∉ T) (hbT : b ∉ T) :
    ∃ K : SimpleGraph V, K.maxDegree = Δ ∧ Linked K univ ∧
      ∀ i ∈ T, ∀ j, K.Adj i j ↔ G.Adj i j := by
  suffices ∀ k : ℕ, ∀ (G : SimpleGraph V) (S : Finset V) (b : V),
      (Sᶜ : Finset V).card = k → Linked G S → Quiet G S → a ∈ S → b ∈ S → G.Adj a b →
      G.maxDegree = Δ → T ⊆ S → b ∉ T →
      ∃ K : SimpleGraph V, K.maxDegree = Δ ∧ Linked K univ ∧
        ∀ i ∈ T, ∀ j, K.Adj i j ↔ G.Adj i j from
    this _ G S b rfl hs hq ha hb hab hdeg hT hbT
  intro k
  induction k with
  | zero =>
    intro H U z hk hU _ _ _ _ hmax _ _
    have he : U = univ := by
      have h := card_eq_zero.mp hk
      ext v
      have hn : v ∉ Uᶜ := by rw [h]; simp
      simpa using hn
    exact ⟨H, hmax, he ▸ hU, fun _ _ _ => Iff.rfl⟩
  | succ k ih =>
    intro H U z hk hU hq' hau hzu haz hmax hu hz
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (Uᶜ : Finset V).card by omega)
    have ht' := mem_compl.mp ht
    have hat : a ≠ t := by rintro rfl; contradiction
    have hzt : z ≠ t := by rintro rfl; contradiction
    let M := splitEdge H a z t
    have hde := split_degrees haz (hq' t ht') hat hzt
    have hu' : M.maxDegree = Δ := by
      refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_) ?_
      · by_cases h : v = t
        · subst v; exact hde.1.trans_le (by omega)
        · exact (hde.2 v h).trans_le ((H.degree_le_maxDegree v).trans hmax.le)
      · have : Nonempty V := ⟨a⟩
        obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
        have hnt : v ≠ t := by
          rintro rfl
          have hz0 : H.neighborFinset v = ∅ := by
            ext j; simp [hq' v ht' j]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hz0, card_empty, hmax] at hv
          omega
        exact le_trans (by rw [hde.2 v hnt, ← hv, hmax]) (M.degree_le_maxDegree v)
    have hq'' : Quiet M (insert t U) := by
      intro v hv j
      rw [mem_insert, not_or] at hv
      rw [split_outside (show v ≠ a by rintro rfl; exact hv.2 hau)
        (show v ≠ z by rintro rfl; exact hv.2 hzu) hv.1]
      exact hq' v hv.2 j
    have hk' : ((insert t U)ᶜ : Finset V).card = k := by
      rw [card_compl, card_insert_of_notMem ht']
      rw [card_compl] at hk
      omega
    have hat' : M.Adj a t := Or.inr (Or.inr ⟨rfl, hat, Or.inl rfl⟩)
    obtain ⟨K, hK, hconn, hh⟩ := ih M _ t hk' (split_linked hU hau hzu ht') hq''
      (mem_insert_of_mem hau) (mem_insert_self _ _) hat' hu' (hu.trans (subset_insert _ _))
      (fun h => ht' (hu h))
    refine ⟨K, hK, hconn, fun i hi j => (hh i hi j).trans ?_⟩
    exact split_outside (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; exact ht' (hu hi)) j

end MixingAudit.Join
