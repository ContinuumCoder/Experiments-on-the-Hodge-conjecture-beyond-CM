import MumfordUpstream.CubicWitnessRegularDirectAnalyticCoefficient

/-! Direct ordinary coefficients across the equal structure morphisms
of the compact modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev V := witnessOriginalComplementOver
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev E := inv (witnessModificationComplementProjection h₀ h₁ hA hdet D hD) ≫
  witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev I := witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD
private abbrev a := Analytification.Base.analytificationMap V

theorem witnessRegularDirectAnalytic_base_eq :
    a ≫ (E h₀ h₁ hA hdet D hD).left.base = a ≫ (I h₀ h₁ hA hdet D hD).left.base :=
  congrArg (fun f : V.left ⟶ (Y h₀ h₁ hA hdet D hD).left => a ≫ f.base)
    (witnessRegularComplementIntoModification_native h₀ h₁ hA hdet D hD).symm

set_option linter.defProp false in
def witnessRegularDirectAnalytic_structureChange (q : ℕ) :=
  ordinaryAnalyticDirectCoefficient_structureChange
    (witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD)
    (I h₀ h₁ hA hdet D hD) (E h₀ h₁ hA hdet D hD)
    (witnessRegularComplementIntoModification_native h₀ h₁ hA hdet D hD)
    (witnessRegularDirectAnalytic_base_eq h₀ h₁ hA hdet D hD) q

#print axioms witnessRegularDirectAnalytic_structureChange

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
