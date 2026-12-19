import CriticalMixing.Ising.Upper.Recursion.Cubic
import CriticalMixing.Ising.Upper.LocalBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The mean response (second bound of Lemma 2.1)

Compare the recursions from one root with fields `0` and `a`, where `|a i| ≤ s`. At a nonroot node where the
scaled message difference `D` is largest, the cubic contraction gives `D + D ^ 3 / 16 ≤ s + D`. Hence every
message difference is at most `(16 s) ^ (1 / 3) / d`, and the root has at most `d + 1` children.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper

/-- At the critical temperature `tanh β = 1 / (Δ - 1)`. -/
theorem tanh_betaC {Δ : ℕ} (h : 3 ≤ Δ) : Real.tanh (betaC Δ) = ((Δ : ℝ) - 1)⁻¹ := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast h
  have h1 : (0 : ℝ) < Δ - 1 := by linarith
  have h2 : ((Δ : ℝ) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h4 : 0 < ((Δ : ℝ) - 1)⁻¹ := by positivity
  have h5 : (0 : ℝ) < Δ - 2 := by linarith
  have e : betaC Δ = Real.artanh ((Δ : ℝ) - 1)⁻¹ := by
    rw [Real.artanh_eq_half_log ⟨by linarith, h2.le⟩, betaC]
    have : (1 + ((Δ : ℝ) - 1)⁻¹) / (1 - ((Δ : ℝ) - 1)⁻¹) = Δ / (Δ - 2) := by
      have h6 : 1 - ((Δ : ℝ) - 1)⁻¹ = (Δ - 2) / (Δ - 1) := by field_simp; ring
      have h7 : 1 + ((Δ : ℝ) - 1)⁻¹ = Δ / (Δ - 1) := by field_simp; ring
      rw [h6, h7]; field_simp
    rw [this]; ring
  rw [e, Real.tanh_artanh ⟨by linarith, h2⟩]

lemma artanh_negate (x : ℝ) : Real.artanh (-x) = -Real.artanh x := by
  have h : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
    rw [← sub_eq_add_neg, sub_neg_eq_add, inv_div]
  unfold Real.artanh
  rw [h, Real.sqrt_inv, Real.log_inv]

lemma tanh_signed [Interaction] (x : ℝ) :
    Real.tanh (signJ * x) = signJ * Real.tanh x := by
  rcases signJ_cases with h | h <;> simp [h, Real.tanh_neg]

lemma tanh_signedBeta [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Real.tanh (signedBeta Δ) = signJ * ((Δ : ℝ) - 1)⁻¹ := by
  rw [signedBeta, tanh_signed, tanh_betaC hΔ]

lemma abs_msg_sub [Interaction] (t x y : ℝ) :
    |Real.artanh (signJ * t * x) - Real.artanh (signJ * t * y)| =
    |Real.artanh (t * x) - Real.artanh (t * y)| := by
  rcases signJ_cases with h | h
  · simp [h]
  · rw [h, neg_one_mul, neg_mul, neg_mul, artanh_negate, artanh_negate, neg_sub_neg, abs_sub_comm]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}
  {Δ : ℕ} {a : V → ℝ} {s : ℝ}

/-- The scaled difference of the messages sent by a node. -/
def msgDiff [Interaction] (Δ : ℕ) (G : SimpleGraph V) (S : Finset V) (τ : V → Bool) (a : V → ℝ) (l : List V) : ℝ :=
  ((Δ : ℝ) - 1) * |Real.artanh (((Δ : ℝ) - 1)⁻¹ * nodeMean (fun _ => signedBeta Δ) G S τ a l) -
    Real.artanh (((Δ : ℝ) - 1)⁻¹ * nodeMean (fun _ => signedBeta Δ) G S τ 0 l)|

/-- The half-log-odds at a free node move by at most the field and the messages of the children. -/
theorem abs_artanh_sub_le [Interaction] (hΔ : 3 ≤ Δ) (ha : ∀ i, |a i| ≤ s) {v : V} (hv : v ∉ S) (p : List V) :
    |Real.artanh (nodeMean (fun _ => signedBeta Δ) G S τ a (v :: p)) -
      Real.artanh (nodeMean (fun _ => signedBeta Δ) G S τ 0 (v :: p))| ≤
      s + ((Δ : ℝ) - 1)⁻¹ * ∑ w ∈ children G (v :: p), msgDiff Δ G S τ a (w :: v :: p) := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h1 : (0 : ℝ) < Δ - 1 := by linarith
  rw [artanh_nodeMean hv, artanh_nodeMean hv, tanh_signedBeta hΔ, Pi.zero_apply]
  rw [show ∀ x y z w : ℝ, x + y + z - (0 + y + w) = x + (z - w) by intros; ring,
    ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add (ha v) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => le_of_eq ?_
  rw [msgDiff, abs_msg_sub]; field_simp

/-- The nonroot nodes of all recursions. -/
def innerNodes (G : SimpleGraph V) : Finset (List V) :=
  (univ : Finset V).biUnion fun u => (range (Fintype.card V)).biUnion fun j =>
    Shared.pathsTo G u (j + 1)

theorem mem_innerNodes {v w : V} {p : List V} :
    w :: v :: p ∈ innerNodes G ↔ (w :: v :: p).Nodup ∧ (w :: v :: p).IsChain G.Adj := by
  simp only [innerNodes, mem_biUnion, mem_univ, true_and, mem_range, Shared.mem_pathsTo]
  constructor
  · rintro ⟨u, j, -, h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(w :: v :: p).getLast (by simp), p.length, ?_, h1, h2, List.getLast?_eq_getLast_of_ne_nil _,
      by simp⟩
    have := h1.length_le_card
    simp only [List.length_cons] at this; omega

/-- Every message difference satisfies `D ^ 3 ≤ 16 s`. -/
theorem msgDiff_cube_le [Interaction] (hΔ : 3 ≤ Δ) (hG : G.maxDegree ≤ Δ) (hs : 0 ≤ s) (ha : ∀ i, |a i| ≤ s)
    {l : List V} (hl : l ∈ innerNodes G) : msgDiff Δ G S τ a l ^ 3 ≤ 16 * s := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h1 : (0 : ℝ) < Δ - 1 := by linarith
  have h0 : ∀ l, 0 ≤ msgDiff Δ G S τ a l := fun l => mul_nonneg h1.le (abs_nonneg _)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (innerNodes G) (msgDiff Δ G S τ a) ⟨l, hl⟩
  refine (pow_le_pow_left₀ (h0 l) (hmax l hl) 3).trans ?_
  match m, hm, hmax with
  | [], hm, _ => simp [innerNodes, Shared.mem_pathsTo] at hm
  | [w], hm, _ => simp [innerNodes, Shared.mem_pathsTo] at hm
  | w :: v :: p, hm, hmax =>
    set D := msgDiff Δ G S τ a (w :: v :: p) with hD
    by_cases hw : w ∈ S
    · have : D = 0 := by rw [hD, msgDiff, nodeMean_of_mem hw, nodeMean_of_mem hw]; simp
      rw [this]; linarith
    obtain ⟨hn, hc⟩ := mem_innerNodes.1 hm
    have hadj := (List.isChain_cons_cons.1 hc).1
    have hwp := (List.nodup_cons.1 hn).1
    -- there are at most `Δ - 1` children
    have hk : ((children G (w :: v :: p)).card : ℝ) ≤ Δ - 1 := by
      have hsub : insert v (children G (w :: v :: p)) ⊆ G.neighborFinset w := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.1 hy with rfl | hy
        exacts [hadj, ((mem_children hwp).1 hy).1]
      have h := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun h => ((mem_children hwp).1 h).2 (by simp),
        SimpleGraph.card_neighborFinset_eq_degree] at h
      have h' : (children G (w :: v :: p)).card + 1 ≤ Δ :=
        h.trans ((G.degree_le_maxDegree w).trans hG)
      have : ((children G (w :: v :: p)).card : ℝ) + 1 ≤ Δ := by exact_mod_cast h'
      linarith
    have hsum : ∑ y ∈ children G (w :: v :: p), msgDiff Δ G S τ a (y :: w :: v :: p) ≤
        (Δ - 1) * D := by
      refine (Finset.sum_le_card_nsmul _ _ D fun y hy => hmax _ ?_).trans ?_
      · have h := (mem_children hwp).1 hy
        exact mem_innerNodes.2 ⟨List.nodup_cons.2 ⟨h.2, hn⟩,
          List.isChain_cons_cons.2 ⟨h.1.symm, hc⟩⟩
      · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hk (h0 _)
    have h4 := cubic_contraction (d := (Δ : ℝ) - 1) (by linarith)
      (abs_nodeMean_lt (J := fun _ => signedBeta Δ) (G := G) (τ := τ) (g := a) hw (v :: p))
      (abs_nodeMean_lt (J := fun _ => signedBeta Δ) (G := G) (τ := τ) (g := 0) hw (v :: p))
    have h5 := abs_artanh_sub_le (G := G) (τ := τ) hΔ ha hw (v :: p)
    have h6 : ((Δ : ℝ) - 1)⁻¹ * ∑ y ∈ children G (w :: v :: p),
        msgDiff Δ G S τ a (y :: w :: v :: p) ≤ D := by
      rw [inv_mul_le_iff₀ h1]; exact hsum
    change D + D ^ 3 / 16 ≤ _ at h4
    linarith

/-- **The mean response**, the second bound of Lemma 2.1, with the constant `6`. -/
theorem meanResponse [Interaction] : MeanResponse := by
  refine ⟨6, by norm_num, fun V _ _ G Δ hΔ hG S τ a s ha i => ?_⟩
  have hs : 0 ≤ s := (abs_nonneg _).trans (ha i)
  have hr : 0 ≤ s ^ (1 / 3 : ℝ) := Real.rpow_nonneg hs _
  have hr3 : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
  set r := s ^ (1 / 3 : ℝ) with hrdef
  have hp : ∀ g, IsLaw (critLaw Δ G S τ g) := fun g => critLaw_isLaw
  by_cases hi : i ∈ S
  · have h0 : ∀ g, smean (critLaw Δ G S τ g) i = spin (τ i) := fun g =>
      smean_of_mem (hp g) (fun _ h => pinLaw_eq_zero h) hi
    rw [h0, h0, sub_self, abs_zero]; positivity
  rcases le_or_gt 1 s with h1 | h1
  · have h2 : 1 ≤ r := Real.one_le_rpow h1 (by norm_num)
    have h3 := abs_smean_le_one (hp a) i
    have h4 := abs_smean_le_one (hp 0) i
    exact (abs_sub _ _).trans (by linarith)
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have h4 : (0 : ℝ) < Δ - 1 := by linarith
  have hr1 : r ≤ 1 := Real.rpow_le_one hs h1.le (by norm_num)
  have hsr : s ≤ r := by
    rw [← hr3]; calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1) hr
      _ = r := mul_one r
  -- every message difference is at most `3 r`
  have hmsg : ∀ w ∈ children G [i], msgDiff Δ G S τ a [w, i] ≤ 3 * r := by
    intro w hw
    have hw' := (mem_children (by simp)).1 hw
    have h := msgDiff_cube_le (S := S) (τ := τ) hΔ hG hs ha (l := [w, i])
      (mem_innerNodes.2 ⟨by simpa using hw'.2, by simpa using hw'.1.symm⟩)
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h.trans ?_)
    rw [mul_pow, hr3]; linarith
  have hk : ((children G [i]).card : ℝ) ≤ Δ := by
    have hsub : children G [i] ⊆ G.neighborFinset i := fun y hy =>
      (SimpleGraph.mem_neighborFinset _ _ _).2 ((mem_children (by simp)).1 hy).1
    have h := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h
    exact_mod_cast h.trans ((G.degree_le_maxDegree i).trans hG)
  have hsum : ((Δ : ℝ) - 1)⁻¹ * ∑ w ∈ children G [i], msgDiff Δ G S τ a [w, i] ≤ 5 * r := by
    rw [inv_mul_le_iff₀ h4]
    refine (Finset.sum_le_card_nsmul _ _ _ hmsg).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    nlinarith
  have h5 := abs_artanh_sub_le (G := G) (τ := τ) hΔ ha hi []
  rw [nodeMean_singleton, nodeMean_singleton] at h5
  refine (abs_sub_le_artanh (abs_smean_lt_one _ G τ a hi) (abs_smean_lt_one _ G τ 0 hi)).trans
    (h5.trans ?_)
  linarith

end CriticalMixing.IsingUpper
