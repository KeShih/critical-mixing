import CriticalMixing.Ising.Upper.Influence.Cancellation

/-!
# The derivative loss from one pin, allowing arbitrary signs at its copies
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalMixing.IsingUpper.Influence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- **The effect of one pin.** The factor at a nonroot node with a pinned descendant at depth `l` is close to
`phi b (b ^ l)`, up to the missing children, the fields and the boundary. -/
theorem phi_top_single (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d + 1) {r : ℝ} (hr : 0 ≤ r) {c : Choice V}
    (hc : Adm G d r c) {n l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ n) {x t : List V} {z : V} (hx : IsNode G x)
    (h2 : 2 ≤ x.length) (hcl : Clean d G l x) (hy : z :: t ∈ desc G l x) {e : ℝ} (he0 : 0 ≤ e) (he : 32 ≤ e ^ 2 * n) :
    phi (d : ℝ)⁻¹ (Real.tanh (top G (d : ℝ)⁻¹ {z} c n x)) ≤ phi (d : ℝ)⁻¹ (((d : ℝ)⁻¹) ^ l) +
      4 * (e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x + r * (n + 1)) +
        4 * d ^ l * acc G (d : ℝ)⁻¹ (l + n + 1) (defi d G) x) := by
  obtain ⟨hd', hb0, hb⟩ := inv_bounds hd
  wlog hz : c.sg (z :: t) = true generalizing c
  · have h := this hc.neg (by simpa [Choice.neg] using hz)
    rwa [top_neg hd, Real.tanh_neg, phi_neg] at h
  let c0 : Choice V := zeroChoice c.sg
  let c1 : Choice V := zeroChoice (fun _ => true)
  have s1 : |top G (d : ℝ)⁻¹ {z} c n x - top G (d : ℝ)⁻¹ {z} ⟨fun _ => 0, c.sg, c.fld⟩ n x| ≤ e :=
    top_boundary hd hG {z} c.bd (fun _ => 0) c.sg c.fld (by omega) hx h2 he0 he
  have s2 := (field_aux (G := G) hd {z} (fun _ => 0) c.sg c.fld (fun _ => 0) n).2 x
  simp only [sub_zero] at s2
  have s3 := acc_field_le hd hG hr hc (n + 1) hx h2
  push_cast at s3
  have s4 : |top G (d : ℝ)⁻¹ {z} c n x - top G (d : ℝ)⁻¹ {z} c0 n x| ≤
      e + (Real.artanh (d : ℝ)⁻¹ * acc G (d : ℝ)⁻¹ (n + 1) (defi d G) x + r * (n + 1)) :=
    (abs_sub_le _ _ _).trans (add_le_add s1 (s2.trans s3))
  have se := top_sign_error hd hG n hx h2 hcl hy hz
  have se' := abs_sub_le (top G (d : ℝ)⁻¹ {z} c n x) (top G (d : ℝ)⁻¹ {z} c0 n x)
    (top G (d : ℝ)⁻¹ {z} c1 n x)
  have s5 := phi_lip hb0.le hb (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c n x)).le
    (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c1 n x)).le
  have s6 := tanh_lip (top G (d : ℝ)⁻¹ {z} c n x) (top G (d : ℝ)⁻¹ {z} c1 n x)
  have s7 := tanh_top_ge (sg := fun _ => true) hd (fun _ => rfl) h1 hl hy
  have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  have hp1 : ((d : ℝ)⁻¹) ^ l ≤ 1 := pow_le_one₀ hb0.le (by linarith)
  have s8 := phi_anti hb0.le hb (Real.abs_tanh_lt_one (top G (d : ℝ)⁻¹ {z} c1 n x)).le
    (by rwa [abs_of_nonneg hp0]) (pow_le_pow_left₀ hp0 s7 2)
  have s9 := (abs_le.1 s5).2
  unfold c0 c1 zeroChoice at *
  linarith

end CriticalMixing.IsingUpper.Influence
