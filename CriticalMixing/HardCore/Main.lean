import CriticalMixing.Core.Coupon
import CriticalMixing.Core.HardCoreWeak
import CriticalMixing.HardCore.Lower.Final
import CriticalMixing.HardCore.Upper.Main

/-!
# The critical hard-core model

`hardCoreMixing` combines the entropy estimate `HardCoreUpper.hardCoreDissipationWeak`
with the two lower bounds `hardCoreCoupon` and `HCLower.hardCoreSlow`.
-/

namespace CriticalMixing

/-- The hard-core theorem from the slow observable. -/
theorem hardCoreMixing_of_slow (h : HardCoreSlow) : HardCoreMixing :=
  hardCoreMixing_of_weak HardCoreUpper.hardCoreDissipationWeak h hardCoreCoupon

open HCLower in
/-- Reduction of the hard-core theorem to any admissible quartic estimate. -/
theorem hardCoreMixing_of_oneVar {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (h : OneVarAt c) :
    HardCoreMixing :=
  hardCoreMixing_of_slow (hardCoreSlow_of_oneVar hc hc1 h)

/-- **Optimal mixing of the critical hard-core model**, uniformly in the degree. -/
theorem hardCoreMixing : HardCoreMixing := hardCoreMixing_of_slow HCLower.hardCoreSlow

end CriticalMixing
