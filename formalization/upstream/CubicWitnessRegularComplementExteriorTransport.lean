import MumfordUpstream.CubicWitnessRegularLogComplement
import MumfordUpstream.CubicWitnessRelaxedNativeAlgebraicCoefficient
import MumfordUpstream.ExteriorStructureTransportFixedSource

/-! The original complement has the same algebraic exterior
pullback through the two actual descriptions of the modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14500

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev U := witnessOriginalComplementOver
private abbrev P := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
private abbrev j := witnessModificationComplementInclusion h₀ h₁ hA hdet D hD
private abbrev f := witnessRegularComplementIntoModification h₀ h₁ hA hdet D hD
private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev e := inv (P h₀ h₁ hA hdet D hD)
private abbrev j' := e h₀ h₁ hA hdet D hD ≫ j h₀ h₁ hA hdet D hD

theorem witnessRegularComplementIntoModification_native :
    (f h₀ h₁ hA hdet D hD).left = (j' h₀ h₁ hA hdet D hD).left := by
  let p := P h₀ h₁ hA hdet D hD
  let e₀ := inv p
  let g := j h₀ h₁ hA hdet D hD
  let a := (f h₀ h₁ hA hdet D hD).left
  have h₁' : p.left ≫ a = g.left := by
    change p.left ≫ (witnessOriginalComplementInRegular.left ≫ (k h₀ h₁ hA hdet D hD).left) = _
    rw [← Category.assoc]
    exact witnessCommonOpen_through_regularAmbient h₀ h₁ hA hdet D hD
  have h₂ : p.left ≫ e₀.left = 𝟙 _ := congrArg (fun z => (Over.forget _).map z) (IsIso.hom_inv_id p)
  let : IsIso p.left := inferInstanceAs (IsIso ((Over.forget complexBase).map p))
  apply (cancel_epi p.left).mp
  change p.left ≫ a = p.left ≫ e₀.left ≫ g.left
  rw [← Category.assoc p.left, h₂,Category.id_comp]
  exact h₁'

set_option linter.defProp false in
def witnessRegularComplementExteriorStructureChange (q : ℕ) :=
  exteriorModuleSheafToPushforward_structureChange_fixedSource
    (witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD)
    (f h₀ h₁ hA hdet D hD) (j' h₀ h₁ hA hdet D hD)
    (witnessRegularComplementIntoModification_native h₀ h₁ hA hdet D hD) q

#print axioms witnessRegularComplementIntoModification_native
#print axioms witnessRegularComplementExteriorStructureChange

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
