import MumfordUpstream.CubicWitnessRegularAnalyticLogComparison
import MumfordUpstream.CubicWitnessRegularAnalyticLog

/-! The compact logarithmic complex maps into the actual analytic
logarithmic complex of the regular witness pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

private abbrev Y := witnessRegularAmbientOver
private abbrev I := witnessRegularDivisorInclusion.left.ker
private abbrev j := witnessOriginalComplementInRegular
private abbrev i := I.subschemeι
private abbrev J := witnessRegularDivisorInclusion.left
local instance nativeCompactLogNonempty : Nonempty Y.left :=
  Nonempty.map J (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance nativeCompactLogIntegralAmbient : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance nativeCompactLogIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
private abbrev M (q : ℕ) :=
  analyticCartierLogOrdinaryTermMap j i witnessOriginalRegularLogBoundary_invertible
    witnessRegularLogBoundary_disjoint q
local instance nativeCompactLogCoefficientMono (q : ℕ) : Mono (M q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

def witnessCompactLogToNativeRegularAnalytic :=
  witnessCompactLogRegularAnalyticLiftOriginal hd h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessCompactLogToNativeRegularAnalytic_comp :=
  witnessCompactLogRegularAnalyticLiftOriginal_comp hd h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessCompactLogToNativeRegularAnalytic_four :=
  witnessCompactLogRegularAnalyticLiftOriginal_f_four hd h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessCompactLogToNativeRegularAnalytic_five :=
  witnessCompactLogRegularAnalyticLiftOriginal_f_five hd h₀ h₁ hA hdet D hD hForm

#print axioms witnessCompactLogToNativeRegularAnalytic
#print axioms witnessCompactLogToNativeRegularAnalytic_comp
#print axioms witnessCompactLogToNativeRegularAnalytic_four
#print axioms witnessCompactLogToNativeRegularAnalytic_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
