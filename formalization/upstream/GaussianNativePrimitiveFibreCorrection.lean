import MumfordUpstream.GaussianPrimitiveFibreCorrection
import MumfordUpstream.PrimitiveMiddleFiveHodgeRiemann

/-! The direct degree-five fibre correction on the compact Gaussian family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (geometricConiveau)
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3400
set_option maxHeartbeats 2200000

/-- Every odd class of the compact fivefold has the same fibre restriction
as an odd class of second coniveau. -/
theorem exists_gaussianFibreEdgeCorrection_of_nativePrimitive
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    (hW : Y.W.complexDimension = 5)
    (hChart : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (s : schemeComplexPoints compactPeriodParameterLine)
    (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (hN : geometricConiveau Y.W 1 3 = ⊤)
    (x : Y.W.rationalCohomology 5) (hOdd : pullback Y.sign 5 x = -x) :
    let j := e.hom ≫ complexFibreProjection Y.parameter s
    ∃ y ∈ geometricConiveau Y.W 2 5, pullback Y.sign 5 y = -y ∧
      pullback j 5 y = pullback j 5 x :=
  exists_gaussianFibreEdgeCorrection_of_primitiveHodgeRiemann Y g hW
    (primitiveMiddleFive_ample Y.W hW) hChart s hs F hF e hN x hOdd

#print axioms exists_gaussianFibreEdgeCorrection_of_nativePrimitive

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
