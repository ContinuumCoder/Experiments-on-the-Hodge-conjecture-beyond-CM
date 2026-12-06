import MumfordUpstream.CubicWitnessRegularResidueModule

/-! The actual additive analytic residue arrow is the underlying
holomorphic section of the Cartier module morphism. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1400000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev J := i.ker.subschemeι
private abbrev hJ := witnessRegularCartier_isInvertible

local instance regularFormReadoutNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularFormReadoutCompact : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularFormReadoutIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularFormReadoutClosedSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)

/-- Read the literal residue coefficient in the actual ordinary
closed divisor forms. -/
theorem witnessRegularAnalyticResidue_apply_form (W : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : (analyticCartierLogAdditiveTerm J hJ (q+1)).presheaf.obj (op W)) :
    (witnessRegularAnalyticResidue q).hom.app (op W) a =
      (analyticPushedOrdinaryFormForgetIso (Y := Y) i q).hom.hom.app (op W)
        ((witnessRegularAnalyticResidueModule q).val.app (op W) a) :=
  congrArg (fun s => s.hom.app (op W) a) (witnessRegularAnalyticResidue_module q)

#print axioms witnessRegularAnalyticResidue_apply_form

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
