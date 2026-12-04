import MumfordUpstream.GaussianMarkedAnalyticFibre
import MumfordUpstream.GaussianPrincipalProductChartRestriction
import MumfordUpstream.RationalBettiOpenFibre

/-! The compact Gaussian fibre has the same algebraic realization after
restricting the family to a smaller principal parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace AlgebraicGeometry Polynomial
open Mumford.Cubic Mumford.FiberBettiStalk
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.RationalHigherDirectImageCartesian
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (h : d ∣ g)
  (c : ℂ)
  (hd : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen d).opensRange)
  (hg : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c)

theorem gaussianParameterInclusion_fixedFibre :
    gaussianPrincipalParameterInclusionOfDvd h (gaussianAnalyticFibreParameter g c hg) =
      gaussianAnalyticFibreParameter d c hd := rfl

private abbrev fixedFibreComparison (u : ℂ[X])
    (hu : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen u).opensRange) :
    TopCat.of M.F.analyticSpace ≅
      fiberSpace (gaussianPrincipalRestrictedMap Y u) (gaussianAnalyticFibreParameter u c hu) :=
  TopCat.isoOfHomeo (gaussianSmoothFibreAnalyticComparison Y u c hu M)

/-- Both compact fibre homeomorphisms use the actual complex points of
the same scheme-theoretic fibre projection. -/
theorem gaussianFibreComparison_open :
    (fixedFibreComparison Y c M g hg).hom ≫
      cartesianFibreMap (gaussianPrincipalTotalInclusionOfDvd Y h)
        (gaussianPrincipalTotalInclusionOfDvd_square Y h) (gaussianAnalyticFibreParameter g c hg) =
      (fixedFibreComparison Y c M d hd).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  exact Subtype.ext (Subtype.ext rfl)

#print axioms gaussianFibreComparison_open

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
