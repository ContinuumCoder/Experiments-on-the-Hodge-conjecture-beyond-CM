import MumfordUpstream.CubicWitnessRegularResidueNormalizedModule
import MumfordUpstream.CubicWitnessRegularResidueModule

/-! The additive residue agrees with the normalized analytic module map. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient Mumford.Cubic MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left

local instance nativeResidueMappedNormNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance nativeResidueMappedNormCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueMappedNormAmbientIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private theorem normalizeMappedResidue {C A : Type*} [Category C] [Category A] (F : C ⥤ A)
    {U V : C} {Z : A} {m m' : U ⟶ V} (hm : m = m')
    {r : F.obj U ⟶ Z} {c : F.obj V ⟶ Z} (hr : r = F.map m ≫ c) :
    r = F.map m' ≫ c := by rw [hr,hm]

private abbrev F := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf Y)

set_option linter.defProp false in
def witnessRegularAnalyticResidue_eq_principal (q : ℕ) :=
  normalizeMappedResidue F (witnessRegularAnalyticResidueModule_principal q) (witnessRegularAnalyticResidue_module q)

#print axioms witnessRegularAnalyticResidue_eq_principal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
