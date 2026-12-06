import MumfordUpstream.CubicWitnessRegularResidueClosedTarget
import MumfordUpstream.CubicWitnessRegularResidueLogAgreement

/-! The compact-to-regular analytic coefficient comparison is unchanged
when the regular Cartier residue sequence writes its auxiliary divisor
as the unit ideal. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5800000
set_option maxRecDepth 15000

private abbrev X := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev B := AddCommGrpCat.{0}

local instance comparisonResidueNonempty : Nonempty X.left :=
  Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance comparisonResidueCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance comparisonResidueRegularIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev F := StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev V := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev r (q : ℕ) := (cartierLogTargetIdealIso witnessRegularResidueTotal_isInvertible
  witnessOriginalRegularLogBoundary_invertible (Scheme.IdealSheafData.mul_top i.ker) (q+1)).hom

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev p := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev Q := TopCat.Sheaf.pushforward B (p h₀ h₁ hA hdet D hD)
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessCompactLogToRegularAnalyticResidueTerm_comp (q : ℕ) :=
  let f := k h₀ h₁ hA hdet D hD
  let a := (witnessCompactLogRestrictedToRegularResidue h₀ h₁ hA hdet D hD hForm (q+1)).hom
  let b := (witnessCompactLogRestrictedToRegular h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) (q+1)).hom
  let E := Scheme.Modules.restrictFunctor f.left
  analytifyOpenModuleSquare_forget f (m := 𝟙 _) (e := a) (r := r q) (d := b) <| by
    have hm : E.map (𝟙 _) ≫ b = b := (congrArg (· ≫ b) (E.map_id _)).trans (Category.id_comp b)
    exact (witnessCompactLogRestrictedToRegularResidue_comp h₀ h₁ hA hdet D hD hForm (q+1)).trans hm.symm

#print axioms witnessCompactLogToRegularAnalyticResidueTerm_comp

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
