import MumfordUpstream.AnalyticResidueTermBoundaryRemoval

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1000000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev E : Y.left.IdealSheafData := ⊤

open CubicAlgebraicAmbient in
local instance residueTargetInferredAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueTargetInferredNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance residueTargetInferredIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance residueTargetInferredSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)

def witnessRegularAnalyticResidueTargetInferred (q : ℕ) :=
  analyticCartierResidueTermEmptyBoundaryRemoval (Y := Y) (D := D.left) i (E := E)
    witnessRegularResidueTotal_isInvertible witnessRegularResidueBoundary_isInvertible q
    witnessRegularCartierResidueBasis (unitIdeal_isInvertible Y.left) witnessRegularAdditionalBasis
    (Scheme.IdealSheafData.comap_top i)

#print axioms witnessRegularAnalyticResidueTargetInferred

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
