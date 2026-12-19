import CriticalMixing

open CriticalMixing

#check isingMixing
#check HCLower.oneVar
#check HCLower.hardCoreSlow
#check hardCoreMixing
#print IsingMixing
#print HardCoreMixing
#print HCLower.OneVarAt
#print axioms HCLower.oneVar
#print axioms HCLower.hardCoreSlow
#print axioms HardCoreUpper.hardCoreDissipationWeak
#print axioms hardCoreCoupon
#print axioms isingMixing
#print axioms hardCoreMixing
example : IsingMixing ∧ HardCoreMixing := ⟨isingMixing, hardCoreMixing⟩
