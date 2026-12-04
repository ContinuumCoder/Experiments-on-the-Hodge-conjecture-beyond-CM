import MumfordUpstream.GaussianPrincipalProductChartRestriction
import MumfordUpstream.GaussianSmoothGeometricIntegral

/-! The good geometric properties of a Gaussian family persist on the
smaller common open of the Hilbert covers. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set Polynomial
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev O (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange

theorem gaussianHilbertCoverOpen_good {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    {d g : ℂ[X]} (hdg : d ∣ g) (hg : g ≠ 0)
    (hSmooth : Smooth (Y.parameter.left ∣_ O d)) (hIntegral : GeometricallyIntegral (Y.parameter.left ∣_ O d))
    (hFibre : ∀ c : ℂ, d.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c))
    (hCompact : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y d))
    (hMarked : ContractibleProductChartBasis
      (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d)) :
    Smooth (Y.parameter.left ∣_ O g) ∧ GeometricallyIntegral (Y.parameter.left ∣_ O g) ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
      (∀ c : ℂ, g.eval c ≠ 0 → Nonempty (GaussianSmoothFibre Y c)) ∧
      ∃ c : ℂ, g.eval c ≠ 0 ∧ Nonempty (GaussianSmoothFibre Y c) := by
  have hLe := gaussianPrincipalParameterOpen_le_of_dvd hdg
  obtain ⟨hC,hM⟩ := gaussianPrincipalProductCharts_of_dvd Y hdg hCompact hMarked
  have hF (c : ℂ) (hc : g.eval c ≠ 0) : Nonempty (GaussianSmoothFibre Y c) := by
    obtain ⟨q,hq⟩ := hdg
    rw [hq,eval_mul,mul_ne_zero_iff] at hc
    exact hFibre c hc.1
  obtain ⟨c,hc⟩ := (finite_gaussianPrincipalParameterExcluded g hg).exists_notMem
  have hC₀ : g.eval c ≠ 0 := hc
  exact ⟨smooth_restrict_le Y.parameter.left hLe hSmooth,
    geometricallyIntegral_restrict_le Y.parameter.left hLe hIntegral,
    hC,hM,hF,c,hC₀,hF c hC₀⟩

#print axioms gaussianHilbertCoverOpen_good

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
