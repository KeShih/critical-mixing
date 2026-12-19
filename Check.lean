import CriticalMixing

open CriticalMixing

-- The three rates and the polynomial parametrization.
#check ferroIsingMixing
#check antiIsingMixing
#check hardCoreMixing
#check criticalMixing
#print monoEdges
#print isingPoly
#print ferroC
#print antiC
#print FerromagneticIsingMixing
#print antiScale
#print antiRate
#print AntiferromagneticIsingMixing
#print HardCoreMixing
#print OptimalMixing

example : FerromagneticIsingMixing ∧ AntiferromagneticIsingMixing ∧ HardCoreMixing :=
  ⟨ferroIsingMixing, antiIsingMixing, hardCoreMixing⟩

-- Independent finite-time formulations and graph witnesses.
#print MixingAudit.Sharp
#print MixingAudit.DenseSharp
#print MixingAudit.imbalance
#print MixingAudit.denseTime
#print MixingAudit.VectorUpper
#print MixingAudit.ConnectedLower
#print MixingAudit.BipartiteLower

-- The entropy bound includes zero activities and arbitrarily small divergences.
#print MixingAudit.conditionalBit
#print MixingAudit.EntropyBound
#print MixingAudit.CommonEntropy

example : OptimalMixing ∧ MixingAudit.CommonEntropy :=
  ⟨criticalMixing, MixingAudit.criticalEntropy⟩

-- These fourteen proofs are the targets of the independent comparison.
#print axioms CriticalMixing.isingMixing
#print axioms CriticalMixing.ferroIsingMixing
#print axioms CriticalMixing.antiIsingMixing
#print axioms CriticalMixing.hardCoreMixing
#print axioms CriticalMixing.criticalMixing
#print axioms MixingAudit.isingSharp
#print axioms MixingAudit.ferroSharp
#print axioms MixingAudit.antiSharp
#print axioms MixingAudit.hardCoreSharp
#print axioms MixingAudit.vectorUpper
#print axioms MixingAudit.bipartiteLower
#print axioms MixingAudit.denseSharp
#print axioms MixingAudit.connectedLower
#print axioms MixingAudit.criticalEntropy

-- Additional component checks.
#print axioms antiUpper
#print axioms antiOptimalLower
#print axioms HCLower.oneVar
#print axioms HCLower.hardCoreSlow
#print axioms HardCoreUpper.hardCoreDissipationWeak
#print axioms hardCoreCoupon
#print axioms isingEntropy
#print axioms HardCoreUpper.hardCoreEntropy
#print axioms hardCoreDissipation
