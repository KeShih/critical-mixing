import CriticalMixing.Core.IsingReduction
import CriticalMixing.Ising.Lower.Main
import CriticalMixing.Ising.Upper.Cost.Main
import CriticalMixing.Ising.Upper.Influence.Main
import CriticalMixing.Ising.Upper.Recursion.MeanResponse
import CriticalMixing.Ising.Upper.Reduction
import CriticalMixing.Ising.Upper.Response
import CriticalMixing.Shared.CompareResponse

/-!
# The critical Ising model

`isingMixing` is the final theorem: on `n`-vertex graphs of maximum degree `Δ ≥ 3`, the worst-case mixing
time of the critical Ising model is `Θ(n^{3/2})` with absolute constants.
-/

namespace CriticalMixing

open IsingUpper

/-- Lemma 2.1 of the Ising paper, in the form used by the reduction. -/
theorem marginalMeans : MarginalMeans := marginalMeans_of meanResponse Shared.cubicResponse

/-- **Entropy dissipation for the critical Ising model.** -/
theorem isingDissipation : IsingDissipation :=
  isingDissipation_of marginalMeans discrepancyCost influenceAfterPinning

/-- **Optimal mixing of the critical Ising model.** -/
theorem isingMixing : IsingMixing := isingMixing_of isingDissipation isingSlow

end CriticalMixing
