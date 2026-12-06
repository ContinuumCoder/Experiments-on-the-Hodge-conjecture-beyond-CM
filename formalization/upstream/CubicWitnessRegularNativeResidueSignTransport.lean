import MumfordUpstream.CubicWitnessNativeResidueAtZero
import MumfordUpstream.CubicWitnessRegularNativeRowsOnly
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
local instance nativeResidueSignedNonempty : Nonempty X.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance nativeResidueSignedAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueSignedIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeResidueSignedOrdinaryMono (q : ℕ) :
    Mono (analyticCartierLogOrdinaryTermMap j I.subschemeι hI disjoint q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev L := witnessRegularAnalyticLogCochains witnessRegularAnalyticLogDifferential
private abbrev iso := witnessRegularResidueClosedStructureIso

set_option linter.defProp false in
def witnessRegularNativeResidueSigned (h : WitnessRegularCartierResidueSigned) (q : ℕ) :=
  residueClosedTransport_signed (L := L) iso witnessRegularAnalyticResidue h q


#print axioms witnessRegularNativeResidueSigned
end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
