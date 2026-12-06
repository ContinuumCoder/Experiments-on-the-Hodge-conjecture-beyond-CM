import MumfordUpstream.CubicWitnessRegularClosedCoefficientBridge
import MumfordUpstream.CubicWitnessCompactResidueCochainTerms

/-! Comparison of the two ordinary residue coefficients after the
degree-four and degree-five identifications of the compact complex. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel MumfordUpstream.AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14500

private theorem compareCoefficients {C : Type*} [Category C] {A B D E F G : C}
    (p : A ⟶ B) {x : B ⟶ G} {b : B ⟶ D} {d : D ⟶ E} {e : E ⟶ F} {f : F ⟶ G}
    (h : x = b ≫ d ≫ e ≫ f) : p ≫ x = p ≫ b ≫ (d ≫ e) ≫ f := by
  rw [h,Category.assoc d e f]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev T := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev hCart := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hC := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD (hCart h₀ h₁ hA hdet D hD hForm)
private abbrev hB := witnessCompactCrossingLogBasis h₀ h₁ hA hdet D hD hForm
private abbrev d := cartierLogDifferentialOnBasis (Z := Y h₀ h₁ hA hdet D hD)
  (I := T h₀ h₁ hA hdet D hD) (hC h₀ h₁ hA hdet D hD hForm) 4 (hB h₀ h₁ hA hdet D hD hForm)

set_option linter.defProp false in
def witnessCompactNativeResidueCoefficientEquality_four :=
  compareCoefficients (twoTermPreviousTermIso (d h₀ h₁ hA hdet D hD hForm) 5).hom
    (witnessCompactRegularClosedCoefficient_native h₀ h₁ hA hdet D hD hForm 3)

set_option linter.defProp false in
def witnessCompactNativeResidueCoefficientEquality_five :=
  compareCoefficients (twoTermLastTermIso (d h₀ h₁ hA hdet D hD hForm) 5).hom
    (witnessCompactRegularClosedCoefficient_native h₀ h₁ hA hdet D hD hForm 4)

#print axioms witnessCompactNativeResidueCoefficientEquality_four
#print axioms witnessCompactNativeResidueCoefficientEquality_five

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
