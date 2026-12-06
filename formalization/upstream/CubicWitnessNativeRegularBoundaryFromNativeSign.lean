import MumfordUpstream.CubicWitnessRegularAnalyticBoundaryAssembly
import MumfordUpstream.CubicWitnessRegularNativeResidueSignTransport
import MumfordUpstream.CubicWitnessNativeResidueAtZero
import MumfordUpstream.CubicWitnessNativeResidueScalarAfterCochain
import MumfordUpstream.CubicWitnessNativeResidueDerivedThom
import MumfordUpstream.CubicWitnessPoleBoundaryEndpoint
import MumfordUpstream.CubicWitnessResidueThomBettiReadout

/-! The analytic residue boundary on the certified regular cubic pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000

private abbrev Y := witnessRegularAmbientOver
private abbrev D₀ := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint

local instance nativeRegularBoundaryIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeRegularBoundaryNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D₀.left)
local instance nativeRegularBoundaryIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeRegularBoundaryMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono

private abbrev r := witnessRegularAnalyticResidueNative
private abbrev z₀ := witnessRegularNativeResidueAtZero
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev K := witnessRegularAnalyticClosedCochains
variable (hSigned : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
private abbrev ha := witnessRegularNativeResidueAnnihilate
private abbrev he := witnessRegularNativeResidueRowShortExact

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

set_option linter.defProp false in
def witnessFilteredRegularPoleBoundary_of_nativeSignedResidue :=
  witnessFilteredRegularPoleBoundary_of_analyticResidue r z₀ hSigned ha he
    h₀ h₁ hA hdet D hD hForm witnessRegularClosedResidueDerivedScalar
    (witnessNativeResidueScalarAfterCochain hSigned)
    witnessRegularSignedClosedResidueIso_scalar
    (fun w => witnessCompactNativeResidueDerivedThom r z₀ hSigned ha h₀ h₁ hA hdet D hD hForm
      rfl rfl w)

#print axioms witnessFilteredRegularPoleBoundary_of_nativeSignedResidue

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
