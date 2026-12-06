import MumfordUpstream.CubicWitnessRegularResidueTargetInferred

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left

open CubicAlgebraicAmbient in
local instance residueMorphismAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueMorphismNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance residueMorphismIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

abbrev witnessRegularAnalyticResidueTargetIso := witnessRegularAnalyticResidueTargetInferred

/-- The native analytic Cartier residue written in ordinary forms on the
actual regular divisor. -/
def witnessRegularAnalyticResidue (n : ℕ) :=
  (M.map (witnessRegularResidueLogCoefficientIso n).inv ≫ M.map (witnessRegularAnalyticResidueTerm n).g) ≫
    (witnessRegularAnalyticResidueTargetIso n).hom

theorem witnessRegularAnalyticResidue_factors (n : ℕ) :
    witnessRegularAnalyticResidue n = M.map (witnessRegularResidueLogCoefficientIso n).inv ≫
      M.map (witnessRegularAnalyticResidueTerm n).g ≫ (witnessRegularAnalyticResidueTargetIso n).hom :=
  Category.assoc _ _ _

#print axioms witnessRegularAnalyticResidue
#print axioms witnessRegularAnalyticResidue_factors

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
