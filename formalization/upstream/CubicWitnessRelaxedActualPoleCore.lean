import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient
import MumfordUpstream.AlgebraicPoleStructureTransport
import MumfordUpstream.CubicWitnessRelaxedPoleComplementComparison
import MumfordUpstream.CubicWitnessRelaxedPoleCocycleValue
import MumfordUpstream.AnalytifiedExteriorPullback

/-! The coefficient of the actual top arrow gives the prescribed
ordinary holomorphic cocycle, with its original double pole. -/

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

local instance relaxedActualPoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := Over.mk cubicAmbientToComplex
private abbrev X' := Over.mk compactAmbientSchemeOver.hom
private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y' := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev hY := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD
private abbrev hU := congrArg ((W h₀ h₁ hA hdet D hD).ι ≫ ·) (hY h₀ h₁ hA hdet D hD)
private abbrev hV := congrArg (V.ι ≫ ·) cubicAmbient_structure_eq
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev C := cubicDivisorToAmbient witnessCoefficients
local instance relaxedPoleDivisorQuasiCompact : QuasiCompact C :=
  inferInstanceAs (QuasiCompact (cubicDivisorToAmbient witnessCoefficients))
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessPoleComplementProjection h₀ h₁ hA hdet D hD
private abbrev p' := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

private def algebraicForm (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :
    Γ(exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) 5,⊤) :=
  (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm).app ⊤ u

def witnessRelaxedOriginalPoleAlgebraic_structureChange (hJ₀ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  @ordinaryDoublePoleGlobalAlgebraic_structureChange cubicAmbientScheme _
    cubicAmbientToComplex compactAmbientSchemeOver.hom cubicAmbient_structure_eq C
    relaxedPoleDivisorQuasiCompact V witnessOriginalAlgebraicComplement_disjoint hC 5
    (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection_heq h₀ h₁ hA hdet D hD hJ₀ u)

def witnessRelaxedFiveNativeAlgebraic_readout (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let W₀ := W h₀ h₁ hA hdet D hD
  let hJ₀ := hJ h₀ h₁ hA hdet D hD hForm
  let e := (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ₀).hom
  let a := (exteriorStructureChange (hU h₀ h₁ hA hdet D hD) 5).app ⊤
  congrArg a (moduleOpenAdjunct_app_top W₀ e u)

#print axioms witnessRelaxedOriginalPoleAlgebraic_structureChange
#print axioms witnessRelaxedFiveNativeAlgebraic_readout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
