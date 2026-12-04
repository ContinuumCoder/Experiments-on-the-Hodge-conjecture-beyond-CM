import MumfordUpstream.QuaternionGaussianCurvePairing
import MumfordUpstream.GaussianCompactProjectedBoundary

/-! The Gaussian pairing and the compact graph have the same factors
and the same smooth projective fivefold. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Betti Mumford.Cubic Mumford.GeometricCorrespondences Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev C := compactPeriodVariety .gaussian p hp
private abbrev L := auxiliaryCurveFactors (C p hp) gaussianEllipticFactor

theorem gaussianAuxiliaryCurveFactors_eq_compactFactors :
    L p hp = gaussianCompactFactor p hp := by
  funext i
  fin_cases i <;> rfl

theorem gaussianAuxiliaryCurveProduct_eq_compactProduct :
    productOfCurves (L p hp) = gaussianCompactBettiProduct p hp := rfl

#print axioms gaussianAuxiliaryCurveFactors_eq_compactFactors
#print axioms gaussianAuxiliaryCurveProduct_eq_compactProduct

end
end MumfordUpstream.GaussianAuxiliaryCurves
