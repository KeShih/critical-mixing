import CriticalMixing.HardCore.Upper.Final
import CriticalMixing.HardCore.Upper.Sharp

/-!
# The lane target from the interface statements

The hypotheses are the statements used directly by the reductions. Lemma 3.1, the posterior bridge, the
data processing bound and the sharp bound (3.5) are proved in this directory and do not appear.
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper

/-- **Theorem B with the rate `min 1 √(H / N)`** from the interface statements. -/
theorem hardCoreDissipationWeak_of_interfaces (hbd : MarginalBounds) (hinf : InfluenceBound)
    (h51 : MarginalEntropy) (h34 : RoughDecay) (h36 : FixedTimeEntropy) (h61 : LeadingConstant)
    (h74 : BadRowCost) : HardCoreDissipationWeak :=
  hardCoreDissipationWeak_of
    (generalDissipation_of entropyCurve h34 (sharpDecay_of h61 h74 h51 hinf hbd) h36)

end CriticalMixing.HardCoreUpper
