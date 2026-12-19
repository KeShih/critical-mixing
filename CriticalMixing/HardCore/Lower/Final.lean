import CriticalMixing.HardCore.Lower.UpperMain
import CriticalMixing.HardCore.Lower.LowerMain
import CriticalMixing.HardCore.Lower.Quartic

/-!
# A slow observable at every degree

The quartic estimate bounds the average partition function. Comparing this bound
with the average mass of large occupation imbalances yields the slow observable.
-/

namespace CriticalMixing.HCLower

/-- `HardCoreSlow` from the one-variable inequality (I1). -/
theorem hardCoreSlow_of_oneVar {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (H : OneVarAt c) : HardCoreSlow :=
  slow_of_avg (upperAvg_of hc hc1 H) lowerAvg

/-- The critical hard-core model has a slow observable of order `n √(n/Δ)`. -/
theorem hardCoreSlow : HardCoreSlow := by
  obtain ⟨_, hc, hc1, H⟩ := oneVar
  exact hardCoreSlow_of_oneVar hc hc1 H

end CriticalMixing.HCLower
