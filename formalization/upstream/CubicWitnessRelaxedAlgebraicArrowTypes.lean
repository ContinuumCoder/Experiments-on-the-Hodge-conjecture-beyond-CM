import MumfordUpstream.CubicWitnessRelaxedActualPoleCore

/-! The coefficient of the actual top arrow gives the prescribed
ordinary holomorphic cocycle, with its original double pole. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := Over.mk cubicAmbientToComplex
private abbrev X' := Over.mk compactAmbientSchemeOver.hom
private abbrev Y := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev Y' := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev W := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev hY := witnessModificationStructure_eq_native h₀ h₁ hA hdet D hD
private abbrev hU := congrArg ((W h₀ h₁ hA hdet D hD).ι ≫ ·) (hY h₀ h₁ hA hdet D hD)
private abbrev hV := congrArg (V.ι ≫ ·) cubicAmbient_structure_eq
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessPoleComplementProjection h₀ h₁ hA hdet D hD
private abbrev p' := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

private abbrev aX := (W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom
private abbrev bX := (W h₀ h₁ hA hdet D hD).ι ≫ (Y' h₀ h₁ hA hdet D hD).hom
private abbrev aY := V.ι ≫ X.hom
private abbrev bY := V.ι ≫ X'.hom

def witnessOldPoleExteriorArrow : Over.mk (aX h₀ h₁ hA hdet D hD) ⟶ Over.mk aY :=
  p h₀ h₁ hA hdet D hD

def witnessNativePoleExteriorArrow : Over.mk (bX h₀ h₁ hA hdet D hD) ⟶ Over.mk bY :=
  p' h₀ h₁ hA hdet D hD

theorem witnessPoleExteriorArrow_left :
    (witnessOldPoleExteriorArrow h₀ h₁ hA hdet D hD).left =
    (witnessNativePoleExteriorArrow h₀ h₁ hA hdet D hD).left := rfl

theorem witnessOldPoleExteriorArrow_eq :
    witnessOldPoleExteriorArrow h₀ h₁ hA hdet D hD = p h₀ h₁ hA hdet D hD := rfl

theorem witnessNativePoleExteriorArrow_eq :
    witnessNativePoleExteriorArrow h₀ h₁ hA hdet D hD = p' h₀ h₁ hA hdet D hD := rfl

#print axioms witnessOldPoleExteriorArrow
#print axioms witnessNativePoleExteriorArrow
#print axioms witnessPoleExteriorArrow_left

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
