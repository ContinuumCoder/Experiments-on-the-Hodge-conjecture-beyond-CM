import MumfordUpstream.CubicWitnessCompactClosedOrdinaryCoefficients
import MumfordUpstream.CubicWitnessCompactResidueCochainTerms

/-! The two compact residue components, followed by restriction to the
ordinary holomorphic coefficient on the original regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.TwoTermResidueSequence

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000

private theorem restrictResidueComponent {C : Type*} [Category C] {A B D E F G : C}
    (g : A ⟶ B) (τ : B ⟶ D) (r : D ⟶ E) (p : B ⟶ F) (u : F ⟶ E)
    (q : A ⟶ G) (d : G ⟶ F) (hr : τ ≫ r = p ≫ u) (hg : g ≫ p = q ≫ d) :
    (g ≫ τ) ≫ r = q ≫ d ≫ u := by
  rw [Category.assoc,hr,← Category.assoc g p,hg,Category.assoc]

private theorem restrictResidueComponent_two {C : Type*} [Category C] {A B D E F G H K : C}
    (g : A ⟶ B) (τ : B ⟶ D) (s : D ⟶ H) (t : H ⟶ E)
    (e : B ⟶ B) (p : B ⟶ F) (u : F ⟶ K) (v : K ⟶ E)
    (q : A ⟶ G) (d : G ⟶ F) (he : e = 𝟙 B)
    (hr : τ ≫ s ≫ t = ((e ≫ p) ≫ u) ≫ v) (hg : g ≫ p = q ≫ d) :
    (g ≫ τ) ≫ s ≫ t = q ≫ d ≫ u ≫ v := by
  have hr' : τ ≫ s ≫ t = p ≫ u ≫ v := by rw [hr,he,Category.id_comp,Category.assoc]
  exact restrictResidueComponent g τ (s ≫ t) p (u ≫ v) q d hr' hg

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev h₃ := witnessCompactResidueTwoTermSequence_X₃ h₀ h₁ hA hdet D hD hForm
private abbrev h₂ := witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm

set_option linter.defProp false in
def witnessCompactResiduePlacementThree_id (k : ℤ) :
    (eqToHom (h₃ h₀ h₁ hA hdet D hD hForm)).hom.f k = 𝟙 ((S h₀ h₁ hA hdet D hD hForm).X₃.obj.X k) := rfl

set_option linter.defProp false in
def witnessCompactResiduePlacementTwo_id (k : ℤ) :
    (eqToHom (h₂ h₀ h₁ hA hdet D hD hForm)).hom.f k = 𝟙 ((S h₀ h₁ hA hdet D hD hForm).X₂.obj.X k) := rfl

set_option linter.defProp false in
def witnessCompactResidueRightCoefficient_four :=
  restrictResidueComponent_two _ _ _ _ _ _ _ _ _ _
    (witnessCompactResiduePlacementThree_id h₀ h₁ hA hdet D hD hForm 4)
    (witnessCompactClosedRegularOrdinaryCoefficient_four h₀ h₁ hA hdet D hD hForm)
    (witnessCompactResidueTwoTermSequence_g_four h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessCompactResidueRightCoefficient_five :=
  restrictResidueComponent_two _ _ _ _ _ _ _ _ _ _
    (witnessCompactResiduePlacementThree_id h₀ h₁ hA hdet D hD hForm 5)
    (witnessCompactClosedRegularOrdinaryCoefficient_five h₀ h₁ hA hdet D hD hForm)
    (witnessCompactResidueTwoTermSequence_g_five h₀ h₁ hA hdet D hD hForm)

#print axioms witnessCompactResidueRightCoefficient_four
#print axioms witnessCompactResidueRightCoefficient_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
