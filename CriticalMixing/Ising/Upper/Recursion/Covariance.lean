import CriticalMixing.Ising.Upper.Recursion.PathFormula

/-!
# The covariance bound (3.4)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

theorem card_pathsIn_comm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Finset V)
    (x z : V) (j : ℕ) : (pathsIn G F x z j).card = (pathsIn G F z x j).card := by
  have h : ∀ {x z : V} {l : List V}, l ∈ pathsIn G F x z j → l.reverse ∈ pathsIn G F z x j := by
    intro x z l hl
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨Shared.reverse_mem_simplePaths h1, fun v hv => h2 v (by simpa using hv)⟩
  exact Finset.card_nbij' List.reverse List.reverse (fun _ hl => h hl) (fun _ hl => h hl)
    (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)

theorem pathKernel_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : ℝ) (F : Finset V) (N : ℕ)
    (x z : V) : pathKernel G s F N x z =
      ∑ j ∈ range (N + 1), ((pathsIn G F z x j).card : ℝ) * s ^ j := by
  unfold pathKernel
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_pathsIn_comm G F z x j]
  refine congrArg (fun n : ℕ => (n : ℝ) * s ^ j) (congrArg Finset.card ?_)
  ext l; simp [pathsIn]

/-- **The covariance bound (3.4).** -/
theorem covariancePaths : CovariancePaths := by
  intro V _ _ J G q hJ S τ g i j
  have ht : 0 ≤ Real.tanh q := tanh_nonneg' ((hJ s(i, i)).1.trans (hJ s(i, i)).2)
  have hK : 0 ≤ pathKernel G (Real.tanh q) Sᶜ (Fintype.card V) i j := by
    rw [pathKernel_eq]; exact Finset.sum_nonneg fun _ _ => by positivity
  by_cases hi : i ∈ S
  · rw [scov_of_mem J G τ g hi]; exact ⟨le_rfl, hK⟩
  have hv : 0 < svar (pinLaw J G S τ g) i := by
    rw [svar_eq pinLaw_isLaw]; exact one_sub_sq_pos (abs_smean_lt_one J G τ g hi)
  have h := cov_div_var_eq_sum_paths (J := J) (G := G) (τ := τ) (g := g) hi j
  rw [div_eq_iff hv.ne'] at h
  have h0 : 0 ≤ ∑ k ∈ range (Fintype.card V), ∑ l ∈ pathsIn G Sᶜ j i k, pathProd J G S τ g l :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ => (pathProd_mem hJ l).1
  rw [h]
  refine ⟨mul_nonneg h0 hv.le, (mul_le_of_le_one_right h0 (svar_le_one pinLaw_isLaw i)).trans ?_⟩
  rw [pathKernel_eq, Finset.sum_range_succ]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
  have hlen := (Shared.mem_simplePaths.1 (Finset.mem_filter.1 hl).1).2.2.2.2
  simpa [hlen] using (pathProd_mem (G := G) (S := S) (τ := τ) (g := g) hJ l).2

end CriticalMixing.IsingUpper
