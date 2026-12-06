import MumfordUpstream.CubicWitnessRelaxedFiveToOriginal

/-! The ordinary-pole comparison in degree four uses the same
Cartier ideal map as the comparison for top forms. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local instance witnessSimplePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance witnessSimplePoleSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev I {X Z : Scheme.{0}} (c : Z ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev P {X Z : Scheme.{0}} (c : Z ⟶ X) := Dual.Scheme.Modules.dualObj (I c)
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev Z : Over complexBase := Over.mk ((M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)

abbrev witnessOriginalSimplePoleModule : cubicAmbientScheme.Modules :=
  exteriorModuleSheaf cubicAmbientOverComplex 4 ⊗ P C

abbrev witnessRelaxedSimplePoleModule : (M h₀ h₁ hA hdet D hD).globalModel.Modules :=
  relaxedSimpleModule (Z := Z h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD)
    (G := (J h₀ h₁ hA hdet D hD).ker) (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) 4

/-- The direct image of the compact relaxed degree-four term maps
to the actual original ambient simple-pole module. -/
def witnessRelaxedFourPushforwardToOriginal (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    (Scheme.Modules.pushforward (M h₀ h₁ hA hdet D hD).toBase).obj
      (witnessRelaxedSimplePoleModule h₀ h₁ hA hdet D hD) ⟶ witnessOriginalSimplePoleModule := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let S := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 4
  let a := witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ
  let F := Scheme.Modules.pushforward f
  let Q := (Scheme.Modules.pullback f).obj (P C)
  let hC := cartierIdealModule_isInvertible C (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
  let e := (invertibleDualProjectionIso f (I C) hC).app S
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 4
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 4
  exact F.map ((𝟙 S) ⊗ₘ a) ≫ F.map ((β_ S Q).hom) ≫ e.inv ≫
    ((β_ (P C) (F.obj S)).hom) ≫ (inv v ⊗ₘ 𝟙 (P C))

#print axioms witnessRelaxedFourPushforwardToOriginal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
