import CriticalMixing.Verification.HittingTime
import CriticalMixing.Verification.EdgeProducts

noncomputable section

open CriticalMixing
open scoped Classical ENNReal
namespace MixingAudit

variable {n Δ : ℕ}

theorem ferro_eq (G : Graph n) : ferro n Δ G = isingPoly (ferroC Δ) G := by
  funext x
  rw [ferro, ← Finset.prod_filter, Finset.prod_const]
  rfl

theorem anti_eq (G : Graph n) : anti n Δ G = isingPoly (antiC Δ) G := by
  funext x
  rw [anti, ← Finset.prod_filter, Finset.prod_const]
  rfl

theorem valid_poly [Nonempty (Fin n)] {b : ℝ} (hb : 0 < b) (G : Graph n) :
    Valid (isingPoly b G) := by
  have hp : ∀ x, 0 < isingPoly b G x := fun x => pow_pos hb _
  exact valid ⟨fun x => (hp x).le, Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty⟩

theorem ferroSharp : Sharp ferro isingRate := by
  obtain ⟨c, _, hc, _, lower⟩ := ferroIsingMixing
  obtain ⟨C, hC, upper⟩ := isingUpperCap
  refine ⟨c/2, C, by positivity, hC, fun n Δ hΔ hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hr : 0 < isingRate n Δ := by
    have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold isingRate
    positivity
  have hB : 0 < ferroC Δ := by rw [Ising.ferro_eq hΔ]; positivity
  rw [show ferro n Δ = isingPoly (ferroC Δ) from funext ferro_eq]
  refine ⟨fun G hG => ⟨valid_poly hB G, (first_hit (mul_pos hC hr).le).1 ?_⟩,
    witness hc hr (lower n Δ hΔ hn).1⟩
  rw [Ising.tmix_ferro hΔ]
  exact upper n Δ hΔ hn G hG

theorem antiSharp : AntiSharp := by
  obtain ⟨C, hC, upper⟩ := antiUpper
  refine ⟨1/4608, C, by norm_num, hC, fun n Δ hΔ hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hB : 0 < antiC Δ := by rw [Ising.anti_eq hΔ]; positivity
  rw [show anti n Δ = isingPoly (antiC Δ) from funext anti_eq]
  refine ⟨fun G hG => ⟨valid_poly hB G, (first_hit (mul_pos hC hr).le).1 (upper n Δ hΔ hn G hG)⟩, ?_⟩
  intro h
  obtain ⟨G, hg, hb, ht⟩ := antiLower hΔ h
  refine ⟨G, hg, hb, fun k hk => ?_⟩
  by_contra bad
  have hmix : tmix (isingPoly (antiC Δ) G) ≤ ENNReal.ofReal (k : ℝ) :=
    (first_hit (by positivity)).2 ⟨k, le_rfl, fun x hx => le_of_not_gt fun ht' => bad ⟨x,hx,ht'⟩⟩
  exact (not_lt_of_ge (ht.trans hmix)) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hk)

end MixingAudit
