import MumfordUpstream.CubicWitnessStrictPoleToOriginal
import MumfordUpstream.CubicWitnessOrdinaryLogIso
import MumfordUpstream.CartierRelaxedDifferentialSheaf

/-! An actual section of the compact relaxed double-pole term
extends to an ordinary double-pole section on the original ambient
space through the ideal map and the line-bundle projection formula. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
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
set_option maxHeartbeats 3400000

local instance witnessDoublePoleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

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

abbrev witnessOriginalDoublePoleModule : cubicAmbientScheme.Modules :=
  exteriorModuleSheaf cubicAmbientOverComplex 5 ⊗ (P C ⊗ P C)

abbrev witnessRelaxedDoublePoleModule : (M h₀ h₁ hA hdet D hD).globalModel.Modules :=
  relaxedDoubleModule (Z := Z h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD)
    (G := (J h₀ h₁ hA hdet D hD).ker) (witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD) 5

/-- Clearing the exceptional factors maps the direct image of the
actual relaxed top coefficient to the ordinary double-pole module. -/
def witnessRelaxedFivePushforwardToOriginal (hJ : Cartier (J h₀ h₁ hA hdet D hD)) :
    (Scheme.Modules.pushforward (M h₀ h₁ hA hdet D hD).toBase).obj (witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD) ⟶
      witnessOriginalDoublePoleModule := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let S := witnessCompactExceptionalLogForms h₀ h₁ hA hdet D hD 5
  let a := witnessStrictPoleToOriginal h₀ h₁ hA hdet D hD hJ
  let F := Scheme.Modules.pushforward f
  let hC := cartierIdealModule_isInvertible C (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
  let e := invertibleDualDoubleProjectionIso f (I C) hC S
  let v := witnessCompactOrdinaryToExceptionalLogPushforward h₀ h₁ hA hdet D hD 5
  let : IsIso v := witnessCompactOrdinaryToExceptionalLogPushforward_isIso h₀ h₁ hA hdet D hD 5
  exact F.map ((𝟙 S) ⊗ₘ (a ⊗ₘ a)) ≫ e.hom ≫ (inv v ⊗ₘ 𝟙 (P C ⊗ P C))

/-- The map on actual global sections of the top coefficients. -/
def witnessRelaxedFiveGlobalToOriginal (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (w : Γ(witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD,⊤)) :
    Γ(witnessOriginalDoublePoleModule,⊤) := by
  let f := (M h₀ h₁ hA hdet D hD).toBase
  let S := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
  have hU : f ⁻¹ᵁ (⊤ : cubicAmbientScheme.Opens) = ⊤ := by simp
  let w' : Γ(S,f ⁻¹ᵁ (⊤ : cubicAmbientScheme.Opens)) := S.val.map (eqToHom hU).op w
  exact (witnessRelaxedFivePushforwardToOriginal h₀ h₁ hA hdet D hD hJ).app ⊤ w'

#print axioms witnessRelaxedFivePushforwardToOriginal
#print axioms witnessRelaxedFiveGlobalToOriginal

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
