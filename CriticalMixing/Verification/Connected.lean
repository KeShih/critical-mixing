import CriticalMixing.Verification.HittingTime
import CriticalMixing.Verification.Variants
import CriticalMixing.Verification.Exchange

/-! A connected lower witness for the positive sign, for each admissible n and Δ. -/

noncomputable section
open Finset
open CriticalMixing CriticalMixing.IsingLower
open scoped Classical ENNReal

namespace MixingAudit
namespace Join

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S : Finset V} {Δ : ℕ}

lemma enlarge (hΔ : 3 ≤ Δ) (hne : S.Nonempty) (hc : Closed G S) (hl : Linked G S)
    (hr : ∀ i ∈ S, G.degree i = Δ) :
    ∃ (K : SimpleGraph V) (a b : V), K.maxDegree = Δ ∧ Linked K univ ∧
      ∀ i ∈ S, i ≠ a → i ≠ b → ∀ j, K.Adj i j ↔ G.Adj i j := by
  obtain ⟨a, ha⟩ := hne
  have hpos : 0 < (G.neighborFinset a).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hr a ha]
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hb
  have hbs := hc ha hb
  let H := OnSet G S
  let T := S.filter (fun v => v ≠ a ∧ v ≠ b)
  have hH (i) (hi : i ∈ S) (j) : H.Adj i j ↔ G.Adj i j :=
    ⟨fun h => h.1, fun h => ⟨h, hi, hc hi h⟩⟩
  have hdeg (i) (hi : i ∈ S) : H.degree i = Δ := (deg_congr i (hH i hi)).trans (hr i hi)
  have hmax : H.maxDegree = Δ := by
    refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun i => ?_)
      ((hdeg a ha).symm.le.trans (H.degree_le_maxDegree _))
    by_cases hi : i ∈ S
    · exact (hdeg i hi).le
    · have he : H.neighborFinset i = ∅ := by
        ext j
        rw [SimpleGraph.mem_neighborFinset]
        simp [H, OnSet, hi]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_empty]
      exact Nat.zero_le _
  have hlink : Linked H S := by
    intro c h
    exact hl c fun i j hi hj hij => h _ _ hi hj ⟨hij, hi, hj⟩
  have hquiet : Quiet H S := fun _ hi _ hij => hi hij.2.1
  obtain ⟨K, hK, hconn, hT⟩ := grow hΔ hlink hquiet ha hbs ((hH a ha b).mpr hb) hmax
    (show T ⊆ S from filter_subset _ _) (by simp [T]) (by simp [T])
  refine ⟨K, a, b, hK, hconn, fun i hi hia hib j => ?_⟩
  exact (hT i (mem_filter.mpr ⟨hi, hia, hib⟩) j).trans (hH i hi j)

lemma linked_slow {n : ℕ} (hΔ : 3 ≤ Δ) (hn : Δ < n) :
    ∃ K : Graph n, K.maxDegree = Δ ∧ Linked K univ ∧
    ENNReal.ofReal (1 / (4608 * Real.exp 24) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      tmix (isingWeight (betaC Δ) K) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨G, S, hS, hlink, hr, hdeg⟩ := regular_piece hΔ hn
  obtain ⟨K, a, b, hK, hconn, h⟩ := enlarge hΔ hS.1 hS.2.1 hlink hr
  have h₁ := num_le hΔ hdeg.le hK.le hS.2.1 h
  have h₂ := mul_le_mul_of_nonneg_right hS.2.2 (denom_pos K (betaC Δ)).le
  have h₃ : √(n : ℝ) * S.card / (576 * Real.exp 24) ≤
      num K (betaC Δ) S / denom K (betaC Δ) := by
    rw [div_le_div_iff₀ (by positivity) (denom_pos _ _)]
    apply le_of_mul_le_mul_left _ (denom_pos G (betaC Δ))
    linarith only [h₁, h₂]
  let ι : (↥S) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have he (x : State n) : obs ι x = total S x := by
    rw [← total_embed]
    have he' : univ.map ι = S := by
      ext v
      simp only [mem_map, mem_univ, true_and]
      exact ⟨fun ⟨i,hi⟩ => hi ▸ i.property, fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
    rw [he']
  have hv : √(n : ℝ) * S.card / (576 * Real.exp 24) ≤
      variance (gibbs (isingWeight (betaC Δ) K)) (obs ι) := by
    rw [variance_obs (isingWeight_flip _ _)]
    simp only [he]
    exact h₃
  obtain ⟨v, hv'⟩ := hS.1
  have hd := dirichlet_obs_le (isingWeight_pos (betaC Δ) K) ι
  rw [Fintype.card_coe, Fintype.card_fin] at hd
  refine ⟨K, hK, hconn, ?_⟩
  rw [show 1 / (4608 * Real.exp 24) * (n : ℝ) ^ (3 / 2 : ℝ) =
    1 / (2304 * Real.exp 24) * (n : ℝ) ^ (3 / 2 : ℝ) / 2 by ring]
  refine le_tmix_of_slow (isWeight_ising _ K)
    (dirichlet_obs_pos (isingWeight_pos _ _) ι ⟨v, hv'⟩) ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans (le_trans (le_of_eq ?_) hv)
  rw [CriticalMixing.rpow_three_halves hn0.le]
  field_simp
  ring

end Join

theorem connectedLower : ConnectedLower := by
  refine ⟨1 / (4608 * Real.exp 24), by positivity, fun n Δ hΔ hn => ?_⟩
  obtain ⟨G, hG, hconn, ht⟩ := Join.linked_slow hΔ hn
  have heq : ising n Δ = isingWeight (betaC Δ) := funext (ising_eq hΔ)
  rw [heq]
  refine ⟨G, hG, fun c h i j =>
    hconn c (fun _ _ _ _ hab => h _ _ hab) i (mem_univ i) j (mem_univ j), fun k hk => ?_⟩
  by_contra bad
  have hmix : tmix (isingWeight (betaC Δ) G) ≤ ENNReal.ofReal (k : ℝ) :=
    (first_hit (by positivity)).2 ⟨k, le_rfl, fun x hx => le_of_not_gt fun ht' => bad ⟨x,hx,ht'⟩⟩
  exact (not_lt_of_ge (ht.trans hmix))
    ((ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg _).trans_lt hk)).2 hk)

end MixingAudit
