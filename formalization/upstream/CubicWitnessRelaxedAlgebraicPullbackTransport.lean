import MumfordUpstream.CubicWitnessRelaxedAlgebraicArrowTypes
import MumfordUpstream.AlgebraicPolePullbackStructureTransport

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

local instance transportedPolePullbackMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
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
local instance transportedPolePullbackDivisorQuasiCompact : QuasiCompact C :=
  inferInstanceAs (QuasiCompact (cubicDivisorToAmbient witnessCoefficients))
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessPoleComplementProjection h₀ h₁ hA hdet D hD
private abbrev p' := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

set_option linter.defProp false in
def witnessRelaxedFivePolePullbackTransport (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  @doublePolePullback_structureChange cubicAmbientScheme (W h₀ h₁ hA hdet D hD).toScheme _
    cubicAmbientToComplex compactAmbientSchemeOver.hom
    ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)
    ((W h₀ h₁ hA hdet D hD).ι ≫ (Y' h₀ h₁ hA hdet D hD).hom)
    cubicAmbient_structure_eq (hU h₀ h₁ hA hdet D hD)
    C transportedPolePullbackDivisorQuasiCompact V witnessOriginalAlgebraicComplement_disjoint hC
    (witnessOldPoleExteriorArrow h₀ h₁ hA hdet D hD)
    (witnessNativePoleExteriorArrow h₀ h₁ hA hdet D hD)
    (witnessPoleExteriorArrow_left h₀ h₁ hA hdet D hD) 5
    (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u)
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u)
    (witnessRelaxedFiveOriginalNativeSection_heq h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u)

#print axioms witnessRelaxedFivePolePullbackTransport

set_option linter.defProp false in
def witnessRelaxedFiveNativeAlgebraicAdjunct :=
  let W₀ := W h₀ h₁ hA hdet D hD
  @doublePolePullback_structureChange_adjunct cubicAmbientScheme (Y h₀ h₁ hA hdet D hD).left _ W₀
    cubicAmbientToComplex compactAmbientSchemeOver.hom
    (W₀.ι ≫ (Y h₀ h₁ hA hdet D hD).hom)
    (W₀.ι ≫ (Y' h₀ h₁ hA hdet D hD).hom)
    cubicAmbient_structure_eq (hU h₀ h₁ hA hdet D hD)
    C transportedPolePullbackDivisorQuasiCompact V witnessOriginalAlgebraicComplement_disjoint hC
    (p h₀ h₁ hA hdet D hD) (p' h₀ h₁ hA hdet D hD)
    (witnessPoleExteriorArrow_left h₀ h₁ hA hdet D hD) 5

#print axioms witnessRelaxedFiveNativeAlgebraicAdjunct

set_option linter.defProp false in
def witnessRelaxedFiveNativeAlgebraicAdjunctAt (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let hJ₀ := hJ h₀ h₁ hA hdet D hD hForm
  witnessRelaxedFiveNativeAlgebraicAdjunct h₀ h₁ hA hdet D hD
    (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD hJ₀ u)
    (witnessRelaxedFiveOriginalNativeSection_heq h₀ h₁ hA hdet D hD hJ₀ u)
    (M := M h₀ h₁ hA hdet D hD)

#print axioms witnessRelaxedFiveNativeAlgebraicAdjunctAt

set_option linter.defProp false in
def witnessRelaxedFiveNativeAlgebraic_topShared (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let hJ₀ := hJ h₀ h₁ hA hdet D hD hForm
  let e := (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ₀).hom
  witnessRelaxedFiveNativeAlgebraicAdjunctAt h₀ h₁ hA hdet D hD hForm u
    e u
    (witnessRelaxedFiveComplementAlgebraic_readout h₀ h₁ hA hdet D hD hJ₀ u)

#print axioms witnessRelaxedFiveNativeAlgebraic_topShared


end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
