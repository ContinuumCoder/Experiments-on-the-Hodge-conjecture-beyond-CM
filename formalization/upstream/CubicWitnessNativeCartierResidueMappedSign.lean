import MumfordUpstream.CubicWitnessRegularResidueMappedNormalization
import MumfordUpstream.PrincipalCartierNativeResidueSigned
import MumfordUpstream.CubicWitnessRegularResidueChartCover
import MumfordUpstream.CubicWitnessRegularResidueModule
import MumfordUpstream.CubicWitnessRegularNativeRowsOnly

/-! Apply the analytic signed residue theorem to the literal Cartier
equation and regular divisor of the conductor-seven witness. -/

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
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hT := witnessRegularResidueTotal_isInvertible
private abbrev hD := witnessRegularResidueBoundary_isInvertible
private abbrev hE := unitIdeal_isInvertible Y.left
private abbrev hB := witnessRegularCartierResidueBasis
private abbrev hA := witnessRegularAdditionalBasis
private abbrev hJ := witnessRegularCartier_disjoint
private abbrev f := analyticResidueDivisorInclusion i

local instance nativeResidueChartMappedNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance nativeResidueChartMappedCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeResidueChartMappedAmbientIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeResidueChartMappedComposedSmooth : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)
local instance nativeResidueChartMappedMono : ∀ q,
    Mono (analyticCartierLogOrdinaryTermMap j i.ker.subschemeι hI hJ q) := witnessRegularAnalyticLogOrdinary_mono

private theorem offDivisor :
    Set.range (schemeComplexPoints.map j) ⊆ (Set.range (schemeComplexPoints.map f))ᶜ :=
  analyticResidueComposedPointRange_off j witnessRegularDivisorInclusion
    witnessOriginalComplementInRegular_range

#print axioms offDivisor

private abbrev k := witnessRegularDivisorInclusion

set_option linter.defProp false in
private def nativeResidue_eq (q : ℕ) :=
  congrArg (fun z => z ≫ (analyticResidueOrdinaryCoefficientTransport k q).hom)
    (witnessRegularAnalyticResidue_eq_principal q)

#print axioms nativeResidue_eq

set_option linter.defProp false in
def witnessRegularNativeCartierResidueSigned_mapped (q : ℕ) :=
  principalCartierNativeResidue_signed_of_normalization j k hI hT hD hE hB hA hJ
    witnessRegularAnalyticLogDifferential witnessRegularAnalyticResidueNative nativeResidue_eq
    witnessRegularCartier_complementRange offDivisor exists_witnessRegularResidueAffineChart q

#print axioms witnessRegularNativeCartierResidueSigned_mapped

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

