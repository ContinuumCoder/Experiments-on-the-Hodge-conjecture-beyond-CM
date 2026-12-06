import MumfordUpstream.CubicWitnessRegularLogCoefficients
import MumfordUpstream.AnalyticCartierLogCochain

/-! The compact logarithmic coefficients map to the native analytic
Cartier coefficients on the original regular ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 10000

private abbrev B := AddCommGrpCat.{0}
private abbrev Z := witnessRegularAmbientOver
private abbrev G := witnessRegularDivisorInclusion.left.ker
private abbrev W := TopCat.of (schemeComplexPoints Z)
private abbrev s := Analytification.Base.analytificationMap Z
private abbrev Cartier {X Z : Scheme.{0}} (i : Z ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i

local instance regularAmbientNonemptyForLog : Nonempty Z.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance compactAmbientIntegralForLog : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularAmbientIntegralForLog : IsIntegral Z.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev regularLog (q : ℕ) : Z.left.Modules :=
  cartierLogModule Z G.subschemeι q witnessOriginalRegularLogBoundary_invertible
private abbrev A := StructureMorphism.holomorphicModuleAnalytificationAdjunction Z
private abbrev M (q : ℕ) := analyticCartierLogAdditiveTerm (Y := Z) G.subschemeι
  witnessOriginalRegularLogBoundary_invertible q

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hJ : Cartier (witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD))

private abbrev X : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev L := witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD
private abbrev k := witnessRegularAmbientToModification h₀ h₁ hA hdet D hD
private abbrev F := SheafOfModules.toSheaf (X h₀ h₁ hA hdet D hD).left.ringCatSheaf
private abbrev compactLog (q : ℕ) : (X h₀ h₁ hA hdet D hD).left.Modules :=
  cartierLogModule (X h₀ h₁ hA hdet D hD) (L h₀ h₁ hA hdet D hD).subschemeι q
    (witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD hJ)

def witnessCompactLogToRegularAlgebraicTerm (q : ℕ) :
    compactLog h₀ h₁ hA hdet D hD hJ q ⟶
      (Scheme.Modules.pushforward (k h₀ h₁ hA hdet D hD).left).obj (regularLog q) :=
  (Scheme.Modules.restrictAdjunction (k h₀ h₁ hA hdet D hD).left).homEquiv _ _
    (witnessCompactLogRestrictedToRegular h₀ h₁ hA hdet D hD hJ q).hom

def witnessRegularAnalytificationToCompactZariski : W ⟶ TopCat.of (X h₀ h₁ hA hdet D hD).left :=
  s ≫ (k h₀ h₁ hA hdet D hD).left.base

def witnessCompactLogToRegularAnalyticTerm (q : ℕ) :
    (F h₀ h₁ hA hdet D hD).obj (compactLog h₀ h₁ hA hdet D hD hJ q) ⟶
      (TopCat.Sheaf.pushforward B (witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD)).obj
        (M q) := by
  let p := (k h₀ h₁ hA hdet D hD).left
  let u := A.unit.app (regularLog q)
  let m := witnessCompactLogToRegularAlgebraicTerm h₀ h₁ hA hdet D hD hJ q
  exact (F h₀ h₁ hA hdet D hD).map (m ≫ (Scheme.Modules.pushforward p).map u)

#print axioms witnessCompactLogToRegularAlgebraicTerm
#print axioms witnessCompactLogToRegularAnalyticTerm

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
