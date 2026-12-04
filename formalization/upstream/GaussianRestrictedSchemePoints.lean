import MumfordUpstream.GaussianMarkedRestrictedFamily
import OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction

/-! The smooth proper restrictions certified on schemes are the same
restrictions used as topological maps in the Leray comparisons. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Polynomial
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev B := compactPeriodParameterLine
private abbrev U (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

theorem gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen (g : ℂ[X]) :
    gaussianPrincipalAnalyticParameter g = schemeAnalyticOpen B (U g) := by
  apply Opens.ext
  change Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g)) = _
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  rfl

/-- The literal compact analytic parameter open is homeomorphic to the
complex points of the selected open subscheme. -/
def gaussianPrincipalBasePointsHomeomorph (g : ℂ[X]) :
    schemeComplexPoints (openSchemeOver B (U g)) ≃ₜ gaussianPrincipalAnalyticParameter g :=
  (openSchemePointHomeomorph B (U g)).trans (Homeomorph.setCongr
    (congrArg (fun V : Opens (schemeComplexPoints B) => (V : Set (schemeComplexPoints B)))
      (gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen g).symm))

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

theorem gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen :
    gaussianPrincipalTotalOpen Y g = schemeAnalyticOpen Y.W.toOver (Y.parameter.left ⁻¹ᵁ U g) := by
  apply Opens.ext
  rw [schemeAnalyticOpen_preimage]
  change schemeComplexPoints.map Y.parameter ⁻¹' (gaussianPrincipalAnalyticParameter g : Set _) = _
  rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]

/-- The analytic total space of the scheme restriction is precisely the
actual open total space entering the compact Leray filtration. -/
def gaussianPrincipalTotalPointsHomeomorph :
    schemeComplexPoints (openSchemeOver Y.W.toOver (Y.parameter.left ⁻¹ᵁ U g)) ≃ₜ
      gaussianPrincipalTotalSpace Y g :=
  (openSchemePointHomeomorph Y.W.toOver (Y.parameter.left ⁻¹ᵁ U g)).trans
    (Homeomorph.setCongr (congrArg (fun V : Opens (schemeComplexPoints Y.W.toOver) =>
      (V : Set (schemeComplexPoints Y.W.toOver))) (gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen Y g).symm))

/-- The two point identifications commute with the actual parameter
map on the selected open. -/
theorem gaussianPrincipalRestrictedMap_points
    (x : schemeComplexPoints (openSchemeOver Y.W.toOver (Y.parameter.left ⁻¹ᵁ U g))) :
    gaussianPrincipalBasePointsHomeomorph g
        (schemeComplexPoints.map (restrictedSchemeMap Y.parameter (U g)) x) =
      gaussianPrincipalRestrictedMap Y g (gaussianPrincipalTotalPointsHomeomorph Y g x) := by
  apply Subtype.ext
  change schemeComplexPoints.map (openSchemeInclusion B (U g))
      (schemeComplexPoints.map (restrictedSchemeMap Y.parameter (U g)) x) =
    schemeComplexPoints.map Y.parameter
      (schemeComplexPoints.map (openSchemeInclusion Y.W.toOver (Y.parameter.left ⁻¹ᵁ U g)) x)
  rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,restrictedSchemeMap_inclusion]

#print axioms gaussianPrincipalRestrictedMap_points

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
