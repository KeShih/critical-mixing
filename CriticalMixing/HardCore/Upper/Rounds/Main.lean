import CriticalMixing.HardCore.Upper.Rounds.Tests
import CriticalMixing.HardCore.Upper.Rounds.Mean
import CriticalMixing.HardCore.Upper.Rounds.Occupation
import CriticalMixing.HardCore.Upper.Rounds.Exceptional

/-!
# Section 7: the results of this directory

The proofs are in the sub-namespace `Rounds`, so that auxiliary names do not collide with other parts
of the upper bound.
-/

noncomputable section

namespace CriticalMixing.HardCoreUpper

/-- The deviation bound (7.12). -/
theorem coinDeviation : CoinDeviation := Rounds.coinDeviation

/-- Proposition 7.1, from the scores of Sections 8 and 9. -/
theorem blockTests (hm : ModerateScores) (hh : HighScores) : BlockTests :=
  Rounds.blockTests hm hh Rounds.coinDeviation

/-- Lemma 7.2. -/
theorem secondRoundMean (hW : WeightedSplit) (hB : PosteriorBridge) (hI : InfluenceBound)
    (hC : SubcriticalInfluence) (hM : MarginalBounds) : SecondRoundMean :=
  Rounds.secondRoundMean hW hB hI hC hM

/-- Lemma 7.3. -/
theorem occupationDeficit (hN : NonlinearTilt) (hM : MarginalBounds) : OccupationDeficit :=
  Rounds.occupationDeficit hN hM

/-- Proposition 7.4. -/
theorem badRowCost (hT : BlockTests) (hS : SecondRoundMean) (hO : OccupationDeficit)
    (hW : WeightedSplit) (hSt : StaticWalkSums) (hB : PosteriorBridge) (hL : LargeMarginals)
    (hI : InfluenceBound) (hC : SubcriticalInfluence) (hM : MarginalBounds) : BadRowCost :=
  Rounds.badRowCost hT hS hO hW hSt hB hL hI hC hM

end CriticalMixing.HardCoreUpper
