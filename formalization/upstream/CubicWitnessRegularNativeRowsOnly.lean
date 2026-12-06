import MumfordUpstream.CubicWitnessRegularResidueNativeStructure
import MumfordUpstream.CubicWitnessRegularResidueDegreeZero
import MumfordUpstream.SignedResidueClosedTransport

/-! The signed residue on the Cartier target transports to the ordinary
analytic cochain complex of the original regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.SignedResidueCochainSequence
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000

private abbrev X := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev disjoint := witnessOriginalRegularLog_disjoint
local instance nativeResidueDataNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance nativeResidueDataAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueDataIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeResidueDataOrdinaryMono (q : ℕ) :
    Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI disjoint q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev L := witnessRegularAnalyticLogCochains witnessRegularAnalyticLogDifferential
private abbrev O := witnessRegularAnalyticOrdinaryLogInclusion witnessRegularAnalyticLogDifferential
private abbrev iso := witnessRegularResidueClosedStructureIso
private abbrev sourceOfIso {C : Type*} [Category C] [HasZeroMorphisms C] {A B : CochainComplex C ℕ}
    (_ : A ≅ B) := A
private abbrev K := sourceOfIso iso
private abbrev K' := witnessRegularAnalyticClosedCochains

abbrev WitnessRegularCartierResidueSigned : Prop :=
  ∀ q, L.d (q+1) (q+2) ≫ witnessRegularAnalyticResidue (q+1) =
    witnessRegularAnalyticResidue q ≫ (-K.d q (q+1))

private abbrev c (q : ℕ) := witnessRegularAnalyticResidueTargetIso q ≪≫
  analyticResidueOrdinaryCoefficientTransport witnessRegularDivisorInclusion q

private theorem factorAfterTransport {C : Type*} [Category C] {A B D E F : C}
    (u : A ⟶ B) (v : B ⟶ D) (w : D ⟶ E) (t : E ⟶ F) {r : A ⟶ E}
    (h : r = u ≫ v ≫ w) : r ≫ t = u ≫ v ≫ (w ≫ t) := by
  rw [h,Category.assoc,Category.assoc]

set_option linter.defProp false in
private def nativeResidueFactors (q : ℕ) :=
  factorAfterTransport _ _ _ (analyticResidueOrdinaryCoefficientTransport witnessRegularDivisorInclusion q).hom
    (witnessRegularAnalyticResidue_factors q)

set_option linter.defProp false in
private def regularNativeRows (q : ℕ) :=
  witnessRegularAnalyticOrdinaryResidueTerm_shortExact q (c q) (witnessRegularAnalyticResidueNative q)
    (nativeResidueFactors q)


set_option linter.defProp false in
def witnessRegularNativeResidueAnnihilate (q : ℕ) := (regularNativeRows q).choose

set_option linter.defProp false in
def witnessRegularNativeResidueRowShortExact (q : ℕ) := (regularNativeRows q).choose_spec

#print axioms witnessRegularNativeResidueAnnihilate
#print axioms witnessRegularNativeResidueRowShortExact

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
