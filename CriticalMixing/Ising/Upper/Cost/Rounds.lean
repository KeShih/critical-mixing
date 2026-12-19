import CriticalMixing.Ising.Upper.Cost.Iterate
import CriticalMixing.Ising.Upper.Cost.Schedule

/-!
# Rounds over all edges

One round lowers each coupling magnitude from `q` to `q'` while preserving its sign.
After `N` rounds all couplings vanish. See `controls_crit` for the resulting discrepancy bound.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Function Matrix
open scoped Classical

namespace CriticalMixing.IsingUpper.Cost

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {τ : V → Bool}

theorem pinWeight_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeSet, J e = J' e) (g : V → ℝ) :
    pinWeight J G S τ g = pinWeight J' G S τ g := by
  have : ∀ σ, energy J G σ = energy J' G σ := fun σ =>
    Finset.sum_congr rfl fun e he => by rw [h e (by simpa using he)]
  funext σ
  simp only [pinWeight, this]

theorem Controls.congr {J J' : Sym2 V → ℝ} {U : Matrix V V ℝ} (hU : Controls G S τ J U)
    (h : ∀ e ∈ G.edgeSet, J e = J' e) : Controls G S τ J' U := fun g ξ h1 h2 i => by
  have := hU g ξ h1 h2 i
  rwa [pinLaw, pinWeight_congr h g] at this

/-- The observations of one round over the edges `E`. -/
def round (E : List (Sym2 V)) (s γ : ℝ) : List (Step V) := E.map fun e => ⟨s, γ, e⟩

/-- The factor of a round that lowers the couplings from `cpl d ((k + 1) / N)` to `cpl d (k / N)`. -/
def roundFactor (d : ℝ) (N k : ℕ) : ℝ :=
  (Real.exp (4 * (cpl d (((k : ℝ) + 1) / N) - cpl d ((k : ℝ) / N))) - 1) / 4

/-- The last `k` of the `N` rounds. -/
def steps (E : List (Sym2 V)) (d : ℝ) (N : ℕ) : ℕ → List (Step V)
  | 0 => []
  | k + 1 => round E (((k : ℝ) + 1) / N / d) (roundFactor d N k) ++ steps E d N k

theorem controls_round [Interaction] {q q' : ℝ} (h0 : 0 ≤ q') (hq : q' ≤ q)
    {U : Matrix V V ℝ} (hU0 : Nonneg U) (hU : Controls G S τ (fun _ => signJ * q') U) (E : List (Sym2 V))
    (hE : E.Nodup) (hG : ∀ e ∈ E, e ∈ G.edgeSet) :
    Controls G S τ (fun e => if e ∈ E then signJ * q else signJ * q')
      (chain (Step.mat G Sᶜ) U (round E (Real.tanh q) ((Real.exp (4 * (q - q')) - 1) / 4))) := by
  have hγ : 0 ≤ (Real.exp (4 * (q - q')) - 1) / 4 := by
    have := Real.one_le_exp (by linarith : 0 ≤ 4 * (q - q'))
    linarith
  have hs : 0 ≤ Real.tanh q := tanh_nonneg (h0.trans hq)
  induction E with
  | nil => simpa [round, chain] using hU
  | cons e E ih =>
    have ih' := ih (List.nodup_cons.1 hE).2 fun e he => hG e (by simp [he])
    have he := (List.nodup_cons.1 hE).1
    have hadj := hG e (by simp)
    induction e with
    | _ u v =>
      refine controls_edge (q := q) (l := q - q') (by linarith) (by simpa using hadj)
        (fun e => ?_) (fun e h => ?_) ?_ (chain_nonneg hU0 fun p hp => ?_) ih'
      · split_ifs <;> rw [abs_mul, abs_signJ, one_mul]
        · exact (abs_of_nonneg (h0.trans hq)).le
        · rwa [abs_of_nonneg h0]
      · simp [h]
      · simp [he]; ring
      · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
        exact Step.mat_nonneg G _ hs hγ

theorem roundFactor_nonneg {d : ℝ} (hd : 2 ≤ d) {N k : ℕ} (hk : k + 1 ≤ N) :
    0 ≤ roundFactor d N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ((k : ℝ) + 1) / N ≤ 1 := by rw [div_le_one hN]; exact_mod_cast hk
  have h2 : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N := by gcongr; linarith
  have := cpl_mono (d := d) (by positivity : 0 ≤ (k : ℝ) / N) h2 (by linarith)
  have := Real.one_le_exp (by linarith :
    0 ≤ 4 * (cpl d (((k : ℝ) + 1) / N) - cpl d ((k : ℝ) / N)))
  unfold roundFactor; linarith

theorem steps_nonneg {E : List (Sym2 V)} {d : ℝ} (hd : 2 ≤ d) {N k : ℕ} (hk : k ≤ N) :
    ∀ p ∈ steps E d N k, 0 ≤ p.s ∧ 0 ≤ p.γ := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨by positivity, roundFactor_nonneg hd hk⟩
    · exact ih (by omega) p hp

/-- **All rounds.** -/
theorem controls_steps [Interaction] {d : ℝ} (hd : 2 ≤ d) {E : List (Sym2 V)}
    (hE : E.Nodup) (hG : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    Controls G S τ (fun _ => signJ * cpl d ((k : ℝ) / N))
      (chain (Step.mat G Sᶜ) (diagF Sᶜ) (steps E d N k)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction k with
  | zero =>
    have : cpl d (((0 : ℕ) : ℝ) / N) = 0 := by
      rw [Nat.cast_zero, zero_div, cpl_zero (by linarith)]
    simp only [this, mul_zero]
    exact controls_zero
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hk
    have h2 : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by push_cast; gcongr; linarith
    have h3 := controls_round (cpl_nonneg (d := d) (by positivity) (by linarith))
      (cpl_mono (d := d) (by positivity) h2 (by linarith))
      (chain_nonneg (diagF_nonneg _) fun p hp =>
        Step.mat_nonneg G _ (steps_nonneg hd (by omega) p hp).1 (steps_nonneg hd (by omega) p hp).2)
      (ih (by omega)) E hE fun e he => (hG e).1 he
    rw [tanh_cpl (by positivity) (by linarith)] at h3
    have h4 := h3.congr (J' := fun _ => signJ * cpl d (((k + 1 : ℕ) : ℝ) / N)) fun e he =>
      ite_eq_left ((hG e).2 he)
    rw [steps, chain_append]
    simpa only [roundFactor, Nat.cast_add, Nat.cast_one] using h4

/-- The comparison matrix of the whole procedure. -/
def procF (G : SimpleGraph V) (d : ℝ) (N : ℕ) (F : Finset V) : Matrix V V ℝ :=
  chain (Step.mat G F) (diagF F) (steps G.edgeFinset.toList d N N)

/-- The discrepancies for the critical law. -/
theorem controls_crit [Interaction] {Δ : ℕ} (hΔ : 3 ≤ Δ) {N : ℕ} (hN : 0 < N) :
    Controls G S τ (fun _ => signedBeta Δ) (procF G ((Δ : ℝ) - 1) N Sᶜ) := by
  have h : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have := controls_steps (G := G) (S := S) (τ := τ) (d := (Δ : ℝ) - 1) (by linarith)
    (Finset.nodup_toList G.edgeFinset) (fun e => by simp) hN le_rfl
  rw [div_self (by positivity), cpl_one] at this
  exact this

end CriticalMixing.IsingUpper.Cost
