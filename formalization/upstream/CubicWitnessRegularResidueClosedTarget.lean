import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.CubicWitnessRegularResidueAdditiveUnit
import MumfordUpstream.CubicWitnessLogToRegularAnalyticTerms

/-! The canonical closed direct-image isomorphism carries the regular
residue into the actual analytic strict-divisor sheaf. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0}
  (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)

private theorem pushforwardResidueFactor {C E : Type*} [Category C] [Category E] (F : C ⥤ E)
    {A B D : C} {W : E} {e : W ⟶ F.obj A} {r : A ⟶ B} {s : B ⟶ D}
    {m : A ⟶ D} {k : W ⟶ F.obj B} (h : e ≫ F.map r = k) (hm : m = r ≫ s) :
    e ≫ F.map m = k ≫ F.map s := by
  rw [hm,F.map_comp,← Category.assoc,h]

set_option linter.defProp false in
def witnessCompactRegularAnalyticResidueClosed (q : ℕ) :=
  congrArg (· ≫ (P h₀ h₁ hA hdet D hD).map
    ((SheafOfModules.toSheaf _).map (witnessRegularAnalyticResidueClosedTarget q).hom))
    (witnessCompactRegularAnalyticResidueUnit h₀ h₁ hA hdet D hD hForm q)

set_option linter.defProp false in
def witnessCompactRegularAnalyticResidueSquare (q : ℕ) :=
  pushforwardResidueFactor (SheafOfModules.toSheaf _ ⋙ P h₀ h₁ hA hdet D hD)
    (witnessCompactRegularAnalyticResidueUnit_forget h₀ h₁ hA hdet D hD hForm q)
    (witnessRegularAnalyticResidueClosedFactor q)

#print axioms witnessCompactRegularAnalyticResidueClosed
#print axioms witnessCompactRegularAnalyticResidueSquare

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
