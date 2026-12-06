import MumfordUpstream.CubicWitnessNativeCompactLogLift
import MumfordUpstream.CubicWitnessFullOriginalHypercohomology
import MumfordUpstream.AdditiveHypercohomologyPushforwardComposition

/-! The actual compact logarithmic lift and its regular analytic
restriction have the same ordinary class on the original complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Z := witnessRegularAmbientOver
private abbrev J := witnessOriginalComplementInRegular
private abbrev I := witnessRegularDivisorInclusion.left.ker
private abbrev i := I.subschemeι
private abbrev W := TopCat.of (schemeComplexPoints Z)
private abbrev V := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev b : V ⟶ W := schemeComplexPointsFunctor.map J
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
local instance witnessNativeCompactGlobalDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance witnessNativeCompactGlobalSheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance witnessNativeCompactGlobalSections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance witnessNativeCompactGlobalPush {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  ⟨by intros; rfl⟩
local instance witnessNativeCompactGlobalPushInj {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

local instance nativeGlobalNonempty : Nonempty Z.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance nativeGlobalIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance nativeGlobalIntegral : IsIntegral Z.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance nativeGlobalCoeffMono (q : ℕ) : Mono
    (analyticCartierLogOrdinaryTermMap J i witnessOriginalRegularLogBoundary_invertible
      witnessRegularLogBoundary_disjoint q) := witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev v := witnessRegularAnalyticLogOrdinaryPlus hd

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev T := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev a := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
local instance witnessNativeCompactGlobalWDerived : HasDerivedCategory.{1} (W.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance witnessNativeCompactGlobalVDerived : HasDerivedCategory.{1} (V.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance witnessNativeCompactGlobalTDerived : HasDerivedCategory.{1} ((T h₀ h₁ hA hdet D hD).Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance witnessNativeCompactGlobalAAdd : (P (a h₀ h₁ hA hdet D hD)).Additive :=
  ⟨by intros; rfl⟩
local instance witnessNativeCompactGlobalBAdd : (P b).Additive :=
  ⟨by intros; rfl⟩
local instance witnessNativeCompactGlobalABAdd : (P (b ≫ a h₀ h₁ hA hdet D hD)).Additive :=
  ⟨by intros; rfl⟩
local instance witnessNativeCompactGlobalAInj : (P (a h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  witnessNativeCompactGlobalPushInj _
local instance witnessNativeCompactGlobalBInj : (P b).PreservesInjectiveObjects :=
  witnessNativeCompactGlobalPushInj _
local instance witnessNativeCompactGlobalABInj : (P (b ≫ a h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  witnessNativeCompactGlobalPushInj _
local instance witnessNativeCompactGlobalWSection : (Γ W).Additive :=
  witnessNativeCompactGlobalSections _
local instance witnessNativeCompactGlobalVSection : (Γ V).Additive :=
  witnessNativeCompactGlobalSections _
local instance witnessNativeCompactGlobalTSection : (Γ (T h₀ h₁ hA hdet D hD)).Additive :=
  witnessNativeCompactGlobalSections _

def witnessCompactRegularNativeLogHypercohomology :=
  hypercohomologyAlongPushforward (P (a h₀ h₁ hA hdet D hD)) (Γ (T h₀ h₁ hA hdet D hD)) (Γ W)
    (additivePushforwardSectionsIso (a h₀ h₁ hA hdet D hD)) 5
    (witnessCompactLogToNativeRegularAnalytic h₀ h₁ hA hdet D hD hForm)

def witnessRegularNativeLogOrdinaryHypercohomology :=
  hypercohomologyAlongPushforward (P b) (Γ W) (Γ V) (additivePushforwardSectionsIso b) 5 v

theorem witnessCompactRegularNativeLogHypercohomology_ordinary :
    witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm ≫
      witnessRegularNativeLogOrdinaryHypercohomology =
    witnessStrictFullOriginalHypercohomology h₀ h₁ hA hdet D hD hForm := by
  let a₀ := a h₀ h₁ hA hdet D hD
  let u := witnessCompactLogToNativeRegularAnalytic h₀ h₁ hA hdet D hD hForm
  have hMap :
      additiveCochainPushforwardComp b a₀ u v = witnessStrictOrdinaryOriginalFull h₀ h₁ hA hdet D hD hForm := by
    exact witnessCompactLogToNativeRegularAnalytic_comp h₀ h₁ hA hdet D hD hForm
  have h := additiveHypercohomologyAlongPushforward_comp b a₀ 5 u v
  exact h.symm.trans (congrArg (fun m => hypercohomologyAlongPushforward (P (b ≫ a₀))
    (Γ (T h₀ h₁ hA hdet D hD)) (Γ V) (additivePushforwardSectionsIso (b ≫ a₀)) 5 m) hMap)

#print axioms witnessCompactRegularNativeLogHypercohomology_ordinary

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

