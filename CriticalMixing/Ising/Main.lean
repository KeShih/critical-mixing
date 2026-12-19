import CriticalMixing.Ising.Dense.Lower
import CriticalMixing.Ising.Dense.Upper

/-! # Optimal mixing for both signs of the zero-field Ising model -/

namespace CriticalMixing
open scoped Classical ENNReal

/-- Ferromagnetic mixing in the inverse temperature parametrization. -/
theorem isingMixing : IsingMixing := isingMixing_of isingDissipation isingSlow

/-- Ferromagnetic mixing in the edge activity parametrization. -/
theorem ferroIsingMixing : FerromagneticIsingMixing := by
  obtain ⟨c, C, hc, hC, h⟩ := isingMixing
  refine ⟨c, C, hc, hC, fun n Δ hΔ hn => ?_⟩
  simpa only [worstMix, Ising.tmix_ferro hΔ] using h n Δ hΔ hn

/-- The worst-case order for the reciprocal critical activity, including dense graphs. -/
theorem antiIsingMixing : AntiferromagneticIsingMixing := by
  obtain ⟨C, hC, h⟩ := IsingDense.sharp_upper
  refine ⟨1 / 8192, C, by norm_num, hC, fun n Δ hΔ hn => ⟨?_, ?_⟩⟩
  · obtain ⟨G, hG, _, hslow⟩ := antiOptimalLower hΔ hn
    exact hslow.trans (tmix_le_worstMix (isingPoly (antiC Δ)) hG)
  · exact iSup₂_le fun G hG => h n Δ hΔ hn G hG.le

end CriticalMixing
