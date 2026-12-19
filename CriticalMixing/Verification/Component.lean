import CriticalMixing.Verification.Subdivision
import CriticalMixing.Ising.Dense.Rate
import CriticalMixing.Ising.Lower.Main

/-! Extract a connected component with large susceptibility from an annealed witness. -/
noncomputable section
open Finset
open CriticalMixing IsingLower
open scoped Classical

namespace MixingAudit.Join

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {U S : Finset V} {β : ℝ} {Δ : ℕ}

def total (S : Finset V) (x : V → Bool) := ∑ i ∈ S, spin (x i)

def num (G : SimpleGraph V) (β : ℝ) (S : Finset V) :=
  ∑ x, isingWeight β G x * total S x ^ 2

def denom (G : SimpleGraph V) (β : ℝ) := ∑ x, isingWeight β G x

lemma denom_pos (G : SimpleGraph V) (β : ℝ) : 0 < denom G β :=
  sum_pos (fun x _ => isingWeight_pos _ _ x) univ_nonempty

def rev (S : Finset V) (x : V → Bool) (i : V) : Bool := if i ∈ S then !x i else x i

omit [Fintype V] in
lemma rev_rev (S : Finset V) : Function.Involutive (rev S) := by
  intro x
  funext i
  by_cases h : i ∈ S <;> simp [rev, h]

lemma rev_preserves (hS : Closed G S) (β : ℝ) (x : V → Bool) :
    isingWeight β G (rev S x) = isingWeight β G x := by
  rw [IsingUpper.isingWeight_eq, IsingUpper.isingWeight_eq]
  congr 1
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have h : j ∈ S ↔ i ∈ S := ⟨fun hj => hS hj he.symm, fun hi => hS hi he⟩
    by_cases hi : i ∈ S <;> simp [IsingUpper.bond, rev, h, hi, spin_not]

lemma num_split (hS : Closed G S) (h : S ⊆ U) :
    num G β U = num G β S + num G β (U \ S) := by
  have hs (x : V → Bool) : total U x = total S x + total (U \ S) x := by
    unfold total
    rw [add_comm, sum_sdiff h]
  have hr (x : V → Bool) : total S (rev S x) = -total S x := by
    simp only [total, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [rev, hi, spin_not]
  have hr' (x : V → Bool) : total (U \ S) (rev S x) = total (U \ S) x := by
    exact sum_congr rfl fun i hi => by simp [rev, (mem_sdiff.mp hi).2]
  have hh : (∑ x, isingWeight β G (rev S x) * total U (rev S x) ^ 2) = num G β U :=
    Equiv.sum_comp (rev_rev S).toPerm fun x => isingWeight β G x * total U x ^ 2
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [two_mul]
  conv_lhs => lhs; rw [← hh]
  unfold num
  rw [← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rev_preserves hS, hs, hr, hr', hs]
  ring

def Good (G : SimpleGraph V) (β c : ℝ) (S : Finset V) : Prop :=
  S.Nonempty ∧ Closed G S ∧ c * S.card * denom G β ≤ num G β S

lemma good_component {c : ℝ} (hu : Good G β c U) :
    ∃ S ⊆ U, Good G β c S ∧ Linked G S := by
  let sets := U.powerset.filter (Good G β c)
  have hm : U ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hu⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image sets card ⟨U, hm⟩
  obtain ⟨hsub, hg⟩ := mem_filter.mp hs
  have hsu := mem_powerset.mp hsub
  refine ⟨S, hsu, hg, ?_⟩
  have hsmall (A : Finset V) (hA : A ⊆ S) (hl : A.card < S.card)
      (ha : A.Nonempty) (hc : Closed G A) :
      num G β A < c * A.card * denom G β := by
    exact lt_of_not_ge fun hb => (not_le.mpr hl)
      (hmin A (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans hsu), ha, hc, hb⟩))
  intro col hcol i hi j hj
  by_contra hne
  let A := S.filter fun v => col v = col i
  have hA : A ⊆ S := filter_subset _ _
  have hai : i ∈ A := mem_filter.mpr ⟨hi, rfl⟩
  have haj : j ∈ S \ A := mem_sdiff.mpr ⟨hj, fun h => hne (mem_filter.mp h).2.symm⟩
  have hca : Closed G A := by
    intro x y hx hxy
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    have hy := hg.2.1 hx' hxy
    exact mem_filter.mpr ⟨hy, (hcol _ _ hx' hy hxy).symm.trans he⟩
  have hcb : Closed G (S \ A) := by
    intro x y hx hxy
    obtain ⟨hx', he⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hg.2.1 hx' hxy, fun h => he (hca h hxy.symm)⟩
  have he : ((S \ A).card : ℝ) + A.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hA
  have he' := card_sdiff_add_card_eq_card hA
  have ha := card_pos.mpr ⟨i, hai⟩
  have hb := card_pos.mpr ⟨j, haj⟩
  have h1 := hsmall A hA (by omega) ⟨i, hai⟩ hca
  have h2 := hsmall (S \ A) sdiff_subset (by omega) ⟨j, haj⟩ hcb
  have h3 := hg.2.2
  rw [num_split hca hA, ← he] at h3
  linarith

omit [Fintype V] [DecidableEq V] in
lemma total_embed {W : Type} [Fintype W] (ι : W ↪ V) (x : V → Bool) :
    total (univ.map ι) x = obs ι x := by rw [total, sum_map]; rfl

lemma regular_piece {n : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) :
    ∃ (G : SimpleGraph (Fin n)) (S : Finset (Fin n)), Good G (betaC Δ) (√(n : ℝ) / 576) S ∧
      Linked G S ∧ (∀ i ∈ S, G.degree i = Δ) ∧ G.maxDegree = Δ := by
  let base : LiftBase := ⟨false⟩
  obtain ⟨s, N, ρ, ι, hne, hdeg, hvar⟩ :=
    good_lift hΔ (n := n) (by change Δ + 1 ≤ n; omega)
  let H := liftGraph ρ
  let G := H.map ι
  let U := univ.map ι
  have hreg : ∀ i ∈ U, G.degree i = Δ := by
    intro i hi
    obtain ⟨z, _, rfl⟩ := mem_map.mp hi
    rw [← hdeg z, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, ← card_map ι]
    congr 1
    ext x
    simp only [G, H, SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj, mem_map]
    constructor
    · rintro ⟨a, b, hab, ha, rfl⟩
      exact ⟨b, ι.injective ha ▸ hab, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨z, b, hb, rfl, rfl⟩
  have hU : Good G (betaC Δ) (√(n : ℝ) / 576) U := by
    refine ⟨univ_nonempty.map, ?_, ?_⟩
    · intro i j _ hij
      rw [show G = H.map ι from rfl, SimpleGraph.map_adj] at hij
      obtain ⟨_, b, _, _, rfl⟩ := hij
      exact mem_map_of_mem _ (mem_univ b)
    · rw [variance_obs (isingWeight_flip _ _)] at hvar
      unfold U num
      rw [card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      simp only [total_embed, Nat.cast_mul]
      rw [show √(n : ℝ) / 576 * (s * N) = √(n : ℝ) * (s * N) / 576 by ring]
      exact (le_div_iff₀ (denom_pos G _)).mp hvar
  obtain ⟨S, hS, hgood, hconn⟩ := good_component hU
  exact ⟨G, S, hgood, hconn, fun i hi => by convert hreg i (hS hi), by convert maxDegree_map H hdeg ι⟩

end MixingAudit.Join
