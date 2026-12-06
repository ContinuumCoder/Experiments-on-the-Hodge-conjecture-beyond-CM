import MumfordUpstream.CubicWitnessNormalizedAnalyticResidueSquare
import MumfordUpstream.CubicWitnessRegularResidueMorphisms

/-! The compact residue coefficient restricts to the native analytic
residue on the original regular pair, with both unit factors removed. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12500

private theorem addClosedTarget {C A B : Type*} [Category C] [Category A] [Category B]
    (F : C ⥤ A) (P : A ⥤ B) {M N T : C} {Q : A} {S : B}
    (e e' : M ≅ N) (he : e = e') (g : M ⟶ T) (c : F.obj T ⟶ Q)
    (u : S ⟶ P.obj (F.obj N)) (v : S ⟶ P.obj (F.obj T))
    (r : F.obj N ⟶ Q)
    (hr : r = F.map e.inv ≫ F.map g ≫ c)
    (hu : u ≫ (F ⋙ P).map (e'.inv ≫ g) = v) :
    u ≫ P.map r = v ≫ P.map c := by
  subst e'
  rw [hr,← Category.assoc (F.map e.inv),← F.map_comp,P.map_comp,← Category.assoc]
  exact congrArg (· ≫ P.map c) hu

private abbrev Y := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion.left
local instance actualResidueNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance actualResidueAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance actualResidueIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev η := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
private abbrev F := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev sourceIso (q : ℕ) :=
  η.mapIso (cartierLogTargetIdealIso witnessRegularResidueTotal_isInvertible
    witnessOriginalRegularLogBoundary_invertible (Scheme.IdealSheafData.mul_top i.ker) (q+1))

private theorem residueSourceIso_eq (q : ℕ) :
    witnessRegularResidueLogCoefficientIso q = sourceIso q := rfl

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0}
  (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)

set_option linter.defProp false in
def witnessCompactActualAnalyticResidueSquare (q : ℕ) :=
  addClosedTarget F (P h₀ h₁ hA hdet D hD)
    (witnessRegularResidueLogCoefficientIso q) (sourceIso q) (residueSourceIso_eq q)
    (witnessRegularAnalyticResidueTerm q).g
    (witnessRegularAnalyticResidueTargetIso q).hom _ _ (witnessRegularAnalyticResidue q)
    (witnessRegularAnalyticResidue_factors q)
    (witnessCompactNormalizedRegularAnalyticResidueSquare h₀ h₁ hA hdet D hD hForm q)

#print axioms witnessCompactActualAnalyticResidueSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
