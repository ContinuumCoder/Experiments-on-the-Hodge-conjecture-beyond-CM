import MumfordUpstream.CubicWitnessRelaxedAlgebraicArrowTypes
import MumfordUpstream.AlgebraicStructuralPoleTopDegree
import MumfordUpstream.CubicWitnessRelaxedDegreeFiveRegularFactor
import MumfordUpstream.CubicWitnessRelaxedTopSectionComparison
import MumfordUpstream.CubicWitnessRelaxedTopDegreeIdentify

/-! Evaluation of the actual algebraic top coefficient on the original double-pole section. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

local instance algebraicPoleReadoutMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y' := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev j := (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev hY := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD
private abbrev hU := congrArg ((W h₀ h₁ hA hdet D hD).ι ≫ ·) (hY h₀ h₁ hA hdet D hD)
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev C := cubicDivisorToAmbient witnessCoefficients
local instance algebraicPoleReadoutDivisorQuasiCompact : QuasiCompact C :=
  inferInstanceAs (QuasiCompact (cubicDivisorToAmbient witnessCoefficients))
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessPoleComplementProjection h₀ h₁ hA hdet D hD
private abbrev p' := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

set_option linter.defProp false in
def witnessRelaxedFivePoleStrippedAnalyticValueForDegree (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let hJ₀ := hJ h₀ h₁ hA hdet D hD hForm
  let s := ordinaryDoublePoleGlobalAlgebraic (Over.mk compactAmbientSchemeOver.hom) C V
    witnessOriginalAlgebraicComplement_disjoint hC 5
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ₀ u)
  (exteriorToHolomorphicModuleSheafMap_pullback_section (p' h₀ h₁ hA hdet D hD) 5 ⊤ s).symm.trans
    (witnessNativePoleCocycleOnCommonOpen_val h₀ h₁ hA hdet D hD hJ₀ u)

#print axioms witnessRelaxedFivePoleStrippedAnalyticValueForDegree

set_option linter.defProp false in
def witnessRelaxedFiveStructuralTopDegree (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let W₀ := W h₀ h₁ hA hdet D hD
  let hJ₀ := hJ h₀ h₁ hA hdet D hD hForm
  @structuralPoleTopReadout_to_analyticDegree cubicAmbientScheme
    (Y h₀ h₁ hA hdet D hD).left _ (U h₀ h₁ hA hdet D hD).left
    (j h₀ h₁ hA hdet D hD) (by infer_instance)
    cubicAmbientToComplex compactAmbientSchemeOver.hom
    (W₀.ι ≫ (Y h₀ h₁ hA hdet D hD).hom)
    (U h₀ h₁ hA hdet D hD).hom
    cubicAmbient_structure_eq (hU h₀ h₁ hA hdet D hD)
    C algebraicPoleReadoutDivisorQuasiCompact V witnessOriginalAlgebraicComplement_disjoint hC
    (p h₀ h₁ hA hdet D hD) (p' h₀ h₁ hA hdet D hD)
    (witnessPoleExteriorArrow_left h₀ h₁ hA hdet D hD) 5
    (M h₀ h₁ hA hdet D hD) (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ₀).hom
    (witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm)
    (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm)
    (witnessRelaxedFiveNativeAlgebraic.eq_def h₀ h₁ hA hdet D hD hForm)
    (witnessRelaxedFiveComplementMap.eq_def h₀ h₁ hA hdet D hD hForm)
    _ _
    (witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm))
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5)
    (witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD)
    ((witnessAnalyticTopDegreeRead h₀ h₁ hA hdet D hD).hom.app (op ⊤))
    (witnessOpenAnalyticTopToCompact_top h₀ h₁ hA hdet D hD)
    (witnessRelaxedActualCoefficient_eq_open_from_actual h₀ h₁ hA hdet D hD hForm
      (witnessRelaxedDegreeFiveRegularReadout h₀ h₁ hA hdet D hD hForm))
    _ (witnessRelaxedLastTermTopDegreeRead h₀ h₁ hA hdet D hD) (fun x => x)
    (witnessRelaxedLastTermTopDegreeRead_eq_analytic h₀ h₁ hA hdet D hD)
    u
    (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection_heq h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveComplementAlgebraic_readout h₀ h₁ hA hdet D hD hJ₀ u)
    _ ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) 5).app ⊤)
    (witnessCommonAnalyticSectionValue h₀ h₁ hA hdet D hD 5)
    (witnessOpenAnalyticExteriorMap_top_value h₀ h₁ hA hdet D hD 5)
    (witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD hJ₀ u).val
    (witnessRelaxedFivePoleStrippedAnalyticValueForDegree h₀ h₁ hA hdet D hD hForm u)

#print axioms witnessRelaxedFiveStructuralTopDegree
end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
