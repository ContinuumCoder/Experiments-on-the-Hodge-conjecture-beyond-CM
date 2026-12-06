import MumfordUpstream.CubicTangentRationalConnectivity
import MumfordUpstream.CubicResolvedIntersectionSelection

/-! The tangent chart supplies rational connectedness of every
projective model of the same entire regular cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicCompactAffineChart

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev A (q : CubicPlaneParameter) := coefficients q.rows q.2

theorem rationallyConnected_of_markedCubicTangentChart
    (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.rows q.2))
    [IsIntegral (cubicDivisorScheme (A q))]
    (ha : (A q).a6.f ≠ 0)
    (χ : CompactAffineRingAt (A q) false →ₐ[ℂ] ℂ)
    (hχ : χ (finiteTangentOpenEquation (A q)) ≠ 0)
    (W : Variety) (u : movingCubicRegularOver q hJ ⟶ W.toOver) [IsOpenImmersion u.left] :
    RationallyConnected W := by
  let : IsIntegral (cubicFamilyAlgebraicOver (A q)).left :=
    inferInstanceAs (IsIntegral (cubicDivisorScheme (A q)))
  exact rationallyConnected_of_finiteCubicTangentOpen _ ha χ hχ W
    ⟨_,movingCubicRegularOver_nonempty q hJ,u,movingCubicRegularInclusion q hJ,inferInstance,inferInstance⟩

#print axioms rationallyConnected_of_markedCubicTangentChart

end
end MumfordUpstream.CubicAmbientTopology
