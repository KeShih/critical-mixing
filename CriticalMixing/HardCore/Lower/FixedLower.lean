import CriticalMixing.HardCore.Lower.CntBound
import CriticalMixing.HardCore.Lower.Parity

/-!
# Lower bound on the separation probability for fixed counts

`k` and `l` are the sizes of `S` and `T`, `s` that of the intersection, `K = k (d+1)` and
`2h = (d+1)^2 M`. If `s ≤ k/2`, the separation probability is at least a constant times the probability for a
uniform bijection.
-/

noncomputable section

open Finset

open scoped Nat

namespace CriticalMixing.HCLower

/-- One image class, compared with a uniform `K`-set. -/
lemma cnt_ge {h K j : ℕ} (hK : 0 < K) (hKh : K ≤ h) (hj : 2 * j ≤ K) (hj' : 8 * (2 * j) ≤ 7 * K + 1) :
    ((2 * h)! : ℝ) ≤ 486 * ((cntN h j (K - 2 * j) : ℝ) * ((2 * h).choose K : ℝ)) := by
  obtain ⟨b, hb⟩ : ∃ b, K = 2 * j + b := ⟨K - 2 * j, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, h = j + b + c := ⟨h - j - b, by omega⟩
  subst hb; subst hc
  have e : 2 * j + b - 2 * j = b := by omega
  rw [e]
  have key := cnt_lower j b c hK (by omega)
  have h1 : (1 : ℝ) / 3 ≤ √(((b : ℝ) + 1) / (2 * j + b + 1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have : 8 * (2 * (j : ℝ)) ≤ 7 * (2 * j + b) + 1 := by exact_mod_cast hj'
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  have h2 : (0 : ℝ) ≤ ((2 * (j + b + c))! : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- Comparison of an odd value with its successor, in real form. -/
lemma ratio_aux {d D M P K R r : ℝ} (hd : 2 ≤ d) (hD : D = d + 1) (hM : 8 ≤ M)
    (hR : R ≤ D * M * D) (hPK : P ≤ K) (hKM : M * D ≤ K) (hPd : 2 * d ≤ P) (hr0 : 0 ≤ r)
    (hr : r * (2 * d) ≤ 3 * P) :
    (r + 1) * (R - K + r + 1) ≤ 60 * ((P - r) * (K - r)) := by
  have hP0 : 0 < P := by linarith
  have hD0 : 0 < D := by linarith
  have hMD : 0 < M * D := by positivity
  have h4 : 4 * r ≤ 3 * P := by nlinarith
  have hr2 : (r + 1) * (2 * d) ≤ 5 * P := by linarith
  have hr3 : R - K + r + 1 ≤ D * M * D := by linarith
  have hr4 : P / 4 ≤ P - r := by linarith
  have hr5 : M * D / 4 ≤ K - r := by linarith
  have h1 : (r + 1) * (R - K + r + 1) ≤ (r + 1) * (D * M * D) :=
    mul_le_mul_of_nonneg_left hr3 (by linarith)
  have h2 : (r + 1) * (D * M * D) * (2 * d) ≤ 60 * (P / 4 * (M * D / 4)) * (2 * d) := by
    have a1 : (r + 1) * (2 * d) * (D * M * D) ≤ 5 * P * (D * M * D) :=
      mul_le_mul_of_nonneg_right hr2 (by positivity)
    have a2 : P * (M * D) * (5 * D) ≤ P * (M * D) * (60 / 16 * (2 * d)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h3 := le_of_mul_le_mul_right h2 (by linarith : (0 : ℝ) < 2 * d)
  have h5 : P / 4 * (M * D / 4) ≤ (P - r) * (K - r) :=
    mul_le_mul hr4 hr5 (by positivity) (by linarith)
  linarith

/-- The threshold is above the mean, in real form. -/
lemma threshold_aux {d P K G T : ℝ} (hd : 2 ≤ d) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hK : 8 * d * K ≤ 9 * G) (hT : 3 * P ≤ (T + 1) * (2 * d)) :
    4 * (P * K) ≤ 3 * ((T + 1) * G) := by
  have a1 : P * (8 * d * K) ≤ P * (9 * G) := mul_le_mul_of_nonneg_left hK hP
  have a2 : 3 * G * (3 * P) ≤ 3 * G * ((T + 1) * (2 * d)) :=
    mul_le_mul_of_nonneg_left hT (by linarith)
  have h2 : 4 * (P * K) * (2 * d) ≤ 3 * ((T + 1) * G) * (2 * d) := by linarith
  exact le_of_mul_le_mul_right h2 (by linarith : (0 : ℝ) < 2 * d)

set_option maxHeartbeats 800000 in
theorem fixed_lower {d M k l s h : ℕ} (hd : 2 ≤ d) (hM : 8 ≤ M) (hk : M ≤ k) (hk' : 8 * k ≤ 9 * M)
    (hl : l ≤ M) (hsl : s ≤ l) (hs : 2 * s ≤ k) (hh : 2 * h = (d + 1) * M * (d + 1)) :
    (((((d + 1) * M - l) * (d + 1)).choose (k * (d + 1)) : ℝ)) * ((2 * h)! : ℝ) ≤
      118584 * (((2 * h).choose (k * (d + 1)) : ℝ) *
        ∑ j ∈ range (k * (d + 1) / 2 + 1), (cntN h j (k * (d + 1) - 2 * j) : ℝ) *
          ((((k - s) * (d + 1)).choose (2 * j) : ℝ) *
            ((((d + 1) * M - (k + l - s)) * (d + 1)).choose (k * (d + 1) - 2 * j) : ℝ))) := by
  set D := d + 1 with hD
  set K := k * D with hKdef
  set P := (k - s) * D with hP
  set R := (D * M - (k + l - s)) * D with hR
  have hDM : 3 * M ≤ D * M := Nat.mul_le_mul_right M (by omega)
  have hPR : P + R = (D * M - l) * D := by
    rw [hP, hR, ← add_mul]; congr 1; omega
  -- real versions
  have rd : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have rM : (8 : ℝ) ≤ M := by exact_mod_cast hM
  have rDd : (D : ℝ) = d + 1 := by rw [hD]; push_cast; ring
  have rK : (K : ℝ) = k * D := by rw [hKdef]; push_cast; ring
  have rP : (P : ℝ) = ((k : ℝ) - s) * D := by
    rw [hP, Nat.cast_mul, Nat.cast_sub (by omega)]
  have rk : (M : ℝ) ≤ k := by exact_mod_cast hk
  have rk' : 8 * (k : ℝ) ≤ 9 * M := by exact_mod_cast hk'
  have rs : 2 * (s : ℝ) ≤ k := by exact_mod_cast hs
  have hD0 : (0 : ℝ) < D := by rw [rDd]; linarith
  have rPK : (K : ℝ) ≤ 2 * P := by rw [rK, rP]; nlinarith
  have rPK' : (P : ℝ) ≤ K := by
    rw [rK, rP]; have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; nlinarith
  have rKM : (M : ℝ) * D ≤ K := by rw [rK]; gcongr
  have rPd : 2 * (d : ℝ) ≤ P := by nlinarith
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := by nlinarith
    exact_mod_cast this
  have hKh : K ≤ h := by
    have h1 : 2 * K ≤ 2 * h := by
      rw [hh, hKdef]
      calc 2 * (k * D) = (2 * k) * D := by ring
        _ ≤ (D * M) * D := Nat.mul_le_mul_right D (by omega)
    omega
  -- the threshold
  set T := 3 * P / (2 * d) with hT
  have hT1 : T * (2 * d) ≤ 3 * P := Nat.div_mul_le_self _ _
  have hT2 : 3 * P < (T + 1) * (2 * d) := by
    have := Nat.lt_div_mul_add (a := 3 * P) (b := 2 * d) (by omega)
    rw [← hT] at this; linarith
  have rT1 : (T : ℝ) * (2 * d) ≤ 3 * P := by exact_mod_cast hT1
  have rT2 : 3 * (P : ℝ) ≤ (T + 1) * (2 * d) := by exact_mod_cast hT2.le
  have rT3 : 4 * (T : ℝ) ≤ 3 * P := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hPpos : (0 : ℝ) < P := by linarith
  have hTP : T < P := by
    have : (T : ℝ) < P := by linarith
    exact_mod_cast this
  have hTK : T < K := by
    have : (T : ℝ) < K := by linarith
    exact_mod_cast this
  have rPR : (d : ℝ) * M * D ≤ (P : ℝ) + R := by
    have h1 : d * M * D ≤ P + R := by
      rw [hPR]; refine Nat.mul_le_mul_right D ?_
      have : D * M = d * M + M := by rw [hD]; ring
      omega
    exact_mod_cast h1
  have hTT : 4 * (P * K) ≤ 3 * ((T + 1) * (P + R)) := by
    have h1 : 8 * (d : ℝ) * K ≤ 9 * (P + R) := by
      have a1 : (d : ℝ) * D * (8 * k) ≤ d * D * (9 * M) :=
        mul_le_mul_of_nonneg_left rk' (by positivity)
      rw [rK]; linarith
    have h3 := threshold_aux rd hPpos.le (by positivity : (0 : ℝ) ≤ (P : ℝ) + R) h1 rT2
    exact_mod_cast h3
  have rR : (R : ℝ) ≤ D * M * D := by
    have : R ≤ D * M * D := Nat.mul_le_mul_right D (Nat.sub_le _ _)
    exact_mod_cast this
  have hratio : ∀ r ≤ T, ((r : ℝ) + 1) * (R - K + r + 1) ≤ 60 * (((P : ℝ) - r) * ((K : ℝ) - r)) := by
    intro r hr
    have hr1 : (r : ℝ) ≤ T := by exact_mod_cast hr
    have hr2 : (r : ℝ) * (2 * d) ≤ 3 * P :=
      (mul_le_mul_of_nonneg_right hr1 (by positivity)).trans rT1
    exact ratio_aux rd rDd rM rR rPK' rKM rPd (Nat.cast_nonneg r) hr2
  have hev := hyp_even (B := 60) (by norm_num) hTT hTK hTP hratio
  rw [hPR] at hev
  -- each even class
  have hC0 : (0 : ℝ) ≤ ((2 * h).choose K : ℝ) := Nat.cast_nonneg _
  have hsum : ((2 * h)! : ℝ) * ∑ r ∈ (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1), hyp P R K r
      ≤ 486 * (((2 * h).choose K : ℝ) * ∑ j ∈ range (K / 2 + 1), (cntN h j (K - 2 * j) : ℝ) *
          ((P.choose (2 * j) : ℝ) * (R.choose (K - 2 * j) : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have himg : (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1)
        ⊆ ((range (K / 2 + 1)).filter (fun j => 2 * j ≤ T + 1)).image (fun j => 2 * j) := by
      intro r hr
      simp only [mem_filter, mem_range] at hr
      obtain ⟨a, ha⟩ := hr.2.1
      exact Finset.mem_image.mpr ⟨a, by simp only [mem_filter, mem_range]; omega, by omega⟩
    calc ∑ r ∈ (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1), ((2 * h)! : ℝ) * hyp P R K r
        ≤ ∑ r ∈ ((range (K / 2 + 1)).filter (fun j => 2 * j ≤ T + 1)).image (fun j => 2 * j),
            ((2 * h)! : ℝ) * hyp P R K r :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun r _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (hyp_nonneg _ _ _ _)
      _ = ∑ j ∈ (range (K / 2 + 1)).filter (fun j => 2 * j ≤ T + 1),
            ((2 * h)! : ℝ) * hyp P R K (2 * j) := by
          rw [Finset.sum_image]; intro a _ b _ hab; simpa using hab
      _ ≤ ∑ j ∈ (range (K / 2 + 1)).filter (fun j => 2 * j ≤ T + 1),
            486 * (((2 * h).choose K : ℝ) * ((cntN h j (K - 2 * j) : ℝ) *
              ((P.choose (2 * j) : ℝ) * (R.choose (K - 2 * j) : ℝ)))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [mem_filter, mem_range] at hj
          have hj1 : 2 * j ≤ K := by omega
          have hj2 : 8 * (2 * j) ≤ 7 * K + 1 := by
            have h1 : (2 * j : ℝ) ≤ T + 1 := by exact_mod_cast hj.2
            have h2 : 8 * (2 * (j : ℝ)) ≤ 7 * K + 1 := by nlinarith
            exact_mod_cast h2
          have h3 := cnt_ge hKpos hKh hj1 hj2
          have h4 := hyp_nonneg P R K (2 * j)
          calc ((2 * h)! : ℝ) * hyp P R K (2 * j)
              ≤ 486 * ((cntN h j (K - 2 * j) : ℝ) * ((2 * h).choose K : ℝ)) * hyp P R K (2 * j) := by
                gcongr
            _ = _ := by unfold hyp; ring
      _ ≤ ∑ j ∈ range (K / 2 + 1), 486 * (((2 * h).choose K : ℝ) * ((cntN h j (K - 2 * j) : ℝ) *
              ((P.choose (2 * j) : ℝ) * (R.choose (K - 2 * j) : ℝ)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => by positivity
  have hF : (0 : ℝ) ≤ ((2 * h)! : ℝ) := Nat.cast_nonneg _
  calc ((((D * M - l) * D).choose K : ℝ)) * ((2 * h)! : ℝ)
      = 4 * ((2 * h)! : ℝ) * (((D * M - l) * D).choose K / 4 : ℝ) := by ring
    _ ≤ 4 * ((2 * h)! : ℝ) * ((1 + 60) *
          ∑ r ∈ (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1), hyp P R K r) := by gcongr
    _ = 244 * (((2 * h)! : ℝ) *
          ∑ r ∈ (range (K + 1)).filter (fun r => Even r ∧ r ≤ T + 1), hyp P R K r) := by ring
    _ ≤ 244 * (486 * (((2 * h).choose K : ℝ) * ∑ j ∈ range (K / 2 + 1),
          (cntN h j (K - 2 * j) : ℝ) *
            ((P.choose (2 * j) : ℝ) * (R.choose (K - 2 * j) : ℝ)))) := by gcongr
    _ = _ := by ring

end CriticalMixing.HCLower
