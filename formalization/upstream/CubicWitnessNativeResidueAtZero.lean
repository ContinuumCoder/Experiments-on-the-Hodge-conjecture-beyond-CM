import MumfordUpstream.CubicWitnessRegularResidueNativeStructure
import MumfordUpstream.CubicWitnessRegularResidueDegreeZero

/-! The native residue annihilates the derivative of a zero-form. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev X := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev hD := witnessOriginalRegularLog_disjoint

local instance nativeResidueZeroNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance nativeResidueZeroAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueZeroIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeResidueZeroOrdinaryMono (q : ℕ) :
    Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI hD q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private theorem zeroAfterTransport {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D E : C} {f : A ⟶ B} {g : B ⟶ D} (i : D ⟶ E) (h : f ≫ g = 0) :
    f ≫ (g ≫ i) = 0 := by
  rw [← Category.assoc,h,zero_comp]

set_option linter.defProp false in
def witnessRegularNativeResidueAtZero :=
  zeroAfterTransport (analyticResidueOrdinaryCoefficientTransport witnessRegularDivisorInclusion 0).hom
    witnessRegularAnalyticResidue_d_zero

#print axioms witnessRegularNativeResidueAtZero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
