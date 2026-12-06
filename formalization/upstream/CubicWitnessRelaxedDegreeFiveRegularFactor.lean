import MumfordUpstream.CubicWitnessRelaxedActualCoefficientCancellation
import MumfordUpstream.CubicWitnessExteriorComplementNormalization
import MumfordUpstream.CubicWitnessActualCoefficientRegularShared
import MumfordUpstream.ExteriorRegularSquareNormalization
import MumfordUpstream.ExteriorInferredSquarePrecomposition

/-! Agreement of the ordinary and relaxed analytic maps on regular top forms. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev h := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD
private abbrev f := (witnessModificationComplementOpen h₀ h₁ hA hdet D hD).ι
private abbrev r := witnessRegularToRelaxedFive h₀ h₁ hA hdet D hD hForm
private abbrev s := witnessRelaxedFiveComplementMap h₀ h₁ hA hdet D hD hForm
private abbrev s' := witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm
private abbrev v := exteriorStructureChange (h h₀ h₁ hA hdet D hD) 5
private abbrev t := exteriorModuleSheafToPushforward (j h₀ h₁ hA hdet D hD) 5
private abbrev u := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (j h₀ h₁ hA hdet D hD).left.base).map
  (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5) ≫ witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD
private abbrev u₀ := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (f h₀ h₁ hA hdet D hD).base).map
  (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD 5) ≫ witnessOpenAnalyticTopToCompact h₀ h₁ hA hdet D hD
private abbrev F₀ := SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf

theorem witnessOrdinaryAnalyticTopCoefficient_precompose : witnessOrdinaryAnalyticTopCoefficient h₀ h₁ hA hdet D hD =
    precomposeExteriorCoefficient (F h₀ h₁ hA hdet D hD) (t h₀ h₁ hA hdet D hD) (u h₀ h₁ hA hdet D hD) :=
  witnessOrdinaryAnalyticTopCoefficient_eq_open h₀ h₁ hA hdet D hD

#print axioms witnessOrdinaryAnalyticTopCoefficient_precompose

set_option linter.defProp false in
def witnessRegularToRelaxedNativeSquareNormalized :=
  exteriorRegularSquareNormalization (f h₀ h₁ hA hdet D hD) (h h₀ h₁ hA hdet D hD) 5
    (r h₀ h₁ hA hdet D hD hForm) (s h₀ h₁ hA hdet D hD hForm)
    (witnessRegularToRelaxedFive_comp_complement h₀ h₁ hA hdet D hD hForm)
    (s' h₀ h₁ hA hdet D hD hForm) (witnessRelaxedFiveNativeAlgebraic.eq_def h₀ h₁ hA hdet D hD hForm)
    (t h₀ h₁ hA hdet D hD) (witnessExteriorNativeComplementNormalization h₀ h₁ hA hdet D hD)

#print axioms witnessRegularToRelaxedNativeSquareNormalized

set_option linter.defProp false in
def witnessRelaxedTopOrdinaryOnRegular :=
  (witnessRelaxedActualCoefficient_regularShared h₀ h₁ hA hdet D hD hForm (h h₀ h₁ hA hdet D hD)).trans
    (congrArg (precomposeExteriorCoefficient (F h₀ h₁ hA hdet D hD) (v h₀ h₁ hA hdet D hD))
      (witnessOrdinaryAnalyticTopCoefficient_precompose h₀ h₁ hA hdet D hD))

#print axioms witnessRelaxedTopOrdinaryOnRegular

set_option linter.defProp false in
def witnessRelaxedTopAlgebraicOnRegular :=
  precomposeExteriorCoefficient_squareOf (witnessRegularToRelaxedNativeSquareNormalized h₀ h₁ hA hdet D hD hForm)
    (F₀ h₀ h₁ hA hdet D hD) (u₀ h₀ h₁ hA hdet D hD)

#print axioms witnessRelaxedTopAlgebraicOnRegular

theorem witnessRelaxedDegreeFiveRegularReadout : WitnessRelaxedDegreeFiveRegularReadout h₀ h₁ hA hdet D hD hForm :=
  (witnessRelaxedTopOrdinaryOnRegular h₀ h₁ hA hdet D hD hForm).trans
    (witnessRelaxedTopAlgebraicOnRegular h₀ h₁ hA hdet D hD hForm)

#print axioms witnessRelaxedDegreeFiveRegularReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
