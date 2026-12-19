import CriticalMixing.HardCore.Upper.Assemble
import CriticalMixing.HardCore.Upper.Candidates.Main
import CriticalMixing.HardCore.Upper.DataProc
import CriticalMixing.HardCore.Upper.Entropy.FixedTime
import CriticalMixing.HardCore.Upper.Entropy.MarginalEntropy
import CriticalMixing.HardCore.Upper.Entropy.Subcritical
import CriticalMixing.HardCore.Upper.Entropy.WeightedSplit
import CriticalMixing.HardCore.Upper.High.Main
import CriticalMixing.HardCore.Upper.Influence.Leading
import CriticalMixing.HardCore.Upper.Influence.Row
import CriticalMixing.HardCore.Upper.Influence.Static
import CriticalMixing.HardCore.Upper.Moderate.Main
import CriticalMixing.HardCore.Upper.Recursion.Tilt
import CriticalMixing.HardCore.Upper.Recursion.Tree
import CriticalMixing.HardCore.Upper.Rounds.Main

/-!
# Entropy dissipation for the critical hard-core model

All interface statements of `Interfaces.lean` are proved in the subdirectories. This file puts them
together, so the result has no hypotheses.
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper

/-- The three estimates on the entropy curve, common to both dissipation bounds. -/
theorem entropyEstimates : RoughDecay ∧ SharpDecay ∧ FixedTimeEntropy := by
  have hwalk : WalkContraction := walkContraction weitzRecursion squaredContraction
  have hsub : SubcriticalInfluence := subcriticalInfluence weitzRecursion squaredContraction
  have hinf : InfluenceBound := influenceBound_unconditional
  have hlarge : LargeMarginals := largeMarginals marginalBounds
  have h51 : MarginalEntropy := marginalEntropy hlarge nonlinearTilt marginalBounds
  have h56 : WeightedSplit := weightedSplit hlarge hsub hinf marginalBounds
  have h53 : SubcriticalDissipation :=
    subcriticalDissipation h56 reportDerivative posteriorBridge dataProcessing
  have hmod : ModerateScores :=
    moderateScores (candidateLemma treeComparison weitzRecursion hwalk) hwalk squaredContraction
      coinDeviation weitzRecursion
  have hhigh : HighScores :=
    High.highScores treeComparison weitzRecursion hwalk squaredContraction coinDeviation
  have h74 : BadRowCost :=
    badRowCost (blockTests hmod hhigh) (secondRoundMean h56 posteriorBridge hinf hsub marginalBounds)
      (occupationDeficit nonlinearTilt marginalBounds) h56 staticWalkSums posteriorBridge hlarge hinf
      hsub marginalBounds
  exact ⟨roughDecay h51 entropyCurve posteriorBridge,
    sharpDecay_of (leadingConstant weitzRecursion squaredContraction) h74 h51 hinf marginalBounds,
    fixedTimeEntropy h53 posteriorBridge dataProcessing⟩

/-- The nonlinear estimate allows site-dependent activities. -/
theorem generalDissipation : GeneralDissipation :=
  generalDissipation_of entropyCurve entropyEstimates.1 entropyEstimates.2.1 entropyEstimates.2.2

/-- Entropy dissipation in the range needed for the mixing bound. -/
theorem hardCoreDissipationWeak : HardCoreDissipationWeak :=
  hardCoreDissipationWeak_of generalDissipation

end CriticalMixing.HardCoreUpper
