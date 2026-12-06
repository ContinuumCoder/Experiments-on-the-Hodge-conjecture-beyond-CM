import MumfordUpstream.CubicWitnessAnalyticResidueLogAgreement

/-! The actual analytic residue square with the unit boundary removed
from the source logarithmic sheaf. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

private theorem normalizedResidueSquare {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B E : C} (j : A ≅ B) {S : D} {k : S ⟶ F.obj A} {k' : S ⟶ F.obj B}
    {m : A ⟶ E} {r : S ⟶ F.obj E} (hj : k ≫ F.map j.hom = k') (hm : k ≫ F.map m = r) :
    k' ≫ F.map (j.inv ≫ m) = r := by
  rw [← hj,Category.assoc,← F.map_comp, Iso.hom_inv_id_assoc,hm]

private abbrev Y := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left
local instance normalizedResidueNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance normalizedResidueAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance normalizedResidueRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev η := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
private abbrev F := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf Y)

private abbrev unitIso (q : ℕ) := η.mapIso (cartierLogTargetIdealIso witnessRegularResidueTotal_isInvertible
  witnessOriginalRegularLogBoundary_invertible (Scheme.IdealSheafData.mul_top i.ker) (q+1))

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev p := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (p h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessCompactNormalizedRegularAnalyticResidueSquare (q : ℕ) :=
  normalizedResidueSquare (F ⋙ P h₀ h₁ hA hdet D hD) (unitIso q)
    (witnessCompactLogToRegularAnalyticResidueTerm_comp h₀ h₁ hA hdet D hD hForm q)
    (witnessCompactRegularAnalyticResidueSquare h₀ h₁ hA hdet D hD hForm q)

#print axioms witnessCompactNormalizedRegularAnalyticResidueSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
