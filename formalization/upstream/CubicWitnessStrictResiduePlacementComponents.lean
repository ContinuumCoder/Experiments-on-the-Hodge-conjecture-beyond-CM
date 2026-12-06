import MumfordUpstream.CubicWitnessFilteredResidueLift
import MumfordUpstream.TwoTermSignedPlacementComponents

/-! Read the actual compact residue terms before and after the
degree-one placement of the strict complex. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.TwoTermResidueSequence MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private abbrev B := AddCommGrpCat.{0}
private abbrev P {T W : TopCat.{0}} (f : T ⟶ W) := TopCat.Sheaf.pushforward B f
local instance residuePlacementPushAdd {T W : TopCat.{0}} (f : T ⟶ W) : (P f).Additive :=
  ⟨by intros; rfl⟩

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev i := (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD).base
private abbrev d := witnessStrictResidueDifferential h₀ h₁ hA hdet D hD hForm
private abbrev h := witnessCompactResidueTwoTermSequence_X₃ h₀ h₁ hA hdet D hD hForm

private theorem inverseIsoReadPrefix {E : Type*} [Category E] {T W X Y : E}
    (p : T ⟶ W) {u : W ⟶ X} {v : X ⟶ Y} {q : W ⟶ Y}
    (hu : u ≫ v = q) : (p ≫ u) ≫ v = p ≫ q :=
  (Category.assoc p u v).trans (congrArg (p ≫ ·) hu)

set_option linter.defProp false in
def witnessCompactStrictResiduePlacement_inv_f_four :=
  inverseIsoReadPrefix ((eqToHom (h h₀ h₁ hA hdet D hD hForm)).hom.f 4)
    (shiftedTwoTermPushforward_inv_f_four (P (i h₀ h₁ hA hdet D hD)) (d h₀ h₁ hA hdet D hD hForm))

set_option linter.defProp false in
def witnessCompactStrictResiduePlacement_inv_f_five :=
  inverseIsoReadPrefix ((eqToHom (h h₀ h₁ hA hdet D hD hForm)).hom.f 5)
    (shiftedTwoTermPushforward_inv_f_five (P (i h₀ h₁ hA hdet D hD)) (d h₀ h₁ hA hdet D hD hForm))

#print axioms witnessCompactStrictResiduePlacement_inv_f_four
#print axioms witnessCompactStrictResiduePlacement_inv_f_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
