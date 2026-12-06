import MumfordUpstream.CubicWitnessRegularResidueSquareNative
import MumfordUpstream.AnalytifyOpenModuleSquare
import MumfordUpstream.CubicAmbientIntegral

/-! The analytification unit carries the actual regular-pair residue
square to the underlying additive sheaves. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000

private abbrev X := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left

local instance residueAdditiveUnitNonempty : Nonempty X.left :=
  Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance residueAdditiveUnitCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance residueAdditiveUnitRegularIntegral : IsIntegral X.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

set_option linter.defProp false in
def witnessCompactRegularAnalyticResidueUnit (q : ℕ) :=
  analytifyOpenModuleSquare_of_relation (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD)
    (witnessCompactRegularResidueSquare h₀ h₁ hA hdet D hD hForm q)

set_option linter.defProp false in
def witnessCompactRegularAnalyticResidueUnit_forget (q : ℕ) :=
  analytifyOpenModuleSquare_forget (witnessRegularAmbientToModification h₀ h₁ hA hdet D hD)
    (witnessCompactRegularResidueSquare h₀ h₁ hA hdet D hD hForm q)

#print axioms witnessCompactRegularAnalyticResidueUnit
#print axioms witnessCompactRegularAnalyticResidueUnit_forget

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
