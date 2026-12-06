import MumfordUpstream.CubicWitnessRegularNativeResidueSignTransport
import MumfordUpstream.CubicWitnessResidueTriangleScalar
import MumfordUpstream.CubicWitnessNativeResidueScalar
/-! The analytic residue boundary on the certified regular cubic pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev Y := witnessRegularAmbientOver
private abbrev D₀ := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint

local instance nativeResidueScalarAfterCochainIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueScalarAfterCochainNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D₀.left)
local instance nativeResidueScalarAfterCochainIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeResidueScalarAfterCochainMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono

private abbrev r := witnessRegularAnalyticResidueNative
private abbrev z₀ := witnessRegularNativeResidueAtZero
private abbrev ha := witnessRegularNativeResidueAnnihilate
private abbrev he := witnessRegularNativeResidueRowShortExact

open HomologicalComplex MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.SignedResidueCochainSequence

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev u (s : ℂ) := analyticCartierLogScalar j c hI hJ hd s
private abbrev v (s : ℂ) := witnessRegularAnalyticClosedScalar s

variable (h : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))

set_option linter.defProp false in
def witnessNativeResidueScalarAfterCochain (s : ℂ) :=
  witnessRegularAnalyticResidueTriangle_scalar_second r z₀ h ha he s
    (fun q => witnessRegularAnalyticResidueNative_scalar q s)

#print axioms witnessNativeResidueScalarAfterCochain

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
