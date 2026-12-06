import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain
import MumfordUpstream.ExteriorStructurePreviousTerm

/-! The degree-four coefficient of the compact ordinary map retains
its native exterior structure transport. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev Y₀ := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y₁ := witnessCompactModificationOver h₀ h₁ hA hdet D hD

set_option linter.defProp false in
def witnessRegularAnalyticCochainMap_normalizedPreviousComposition
    (h : (Y₀ h₀ h₁ hA hdet D hD).hom = (Y₁ h₀ h₁ hA hdet D hD).hom) :=
  ordinaryExteriorTwoTerm_structureChange_comp_previousTerm
    (X := (Y₀ h₀ h₁ hA hdet D hD).left)
    (a := (Y₀ h₀ h₁ hA hdet D hD).hom)
    (b := (Y₁ h₀ h₁ hA hdet D hD).hom) h
    (witnessOrdinaryTwoTermToAnalyticCommonOpen h₀ h₁ hA hdet D hD)
    (witnessOrdinaryAnalyticPreviousCoefficient h₀ h₁ hA hdet D hD)
    (witnessOrdinaryTwoTermToAnalyticCommonOpen_previousTerm h₀ h₁ hA hdet D hD)

#print axioms witnessRegularAnalyticCochainMap_normalizedPreviousComposition

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
