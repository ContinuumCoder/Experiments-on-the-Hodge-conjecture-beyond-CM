import MumfordUpstream.CubicWitnessRegularAnalyticToCommon
import MumfordUpstream.AdditiveHypercohomologyReindexedComposition

/-! The ordinary full-complement class is the actual pullback of the
relaxed class of the same compact logarithmic lift. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev P {X Y : TopCat.{0}} (p : X ⟶ Y) := TopCat.Sheaf.pushforward Ab p
local instance fullHypercohomologyDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance fullHypercohomologySheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance fullHypercohomologySections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance fullHypercohomologyPush {X Y : TopCat.{0}} (p : X ⟶ Y) : (P p).Additive :=
  ⟨by intros; rfl⟩
local instance fullHypercohomologyInjective {X Y : TopCat.{0}} (p : X ⟶ Y) : (P p).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects p

private abbrev H (X : TopCat.{0}) :=
  DerivedCategory.Plus.Q ⋙ (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab 5

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev p := witnessOriginalFullToCompactZariski h₀ h₁ hA hdet D hD
private abbrev f := witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD
private abbrev g := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev T := TopCat.of (↥(Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤))
private abbrev V := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev r := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm
private abbrev v := witnessOriginalFullHolomorphicPullback h₀ h₁ hA hdet D hD

local instance strictFullOriginalDerived :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab V) := HasDerivedCategory.standard _
local instance strictFullCommonDerived :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab (T h₀ h₁ hA hdet D hD)) := HasDerivedCategory.standard _
local instance strictFullModificationDerived :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab (Y h₀ h₁ hA hdet D hD)) := HasDerivedCategory.standard _
local instance strictFullAdditive : (P (p h₀ h₁ hA hdet D hD)).Additive :=
  fullHypercohomologyPush _
local instance strictFullInjective : (P (p h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  fullHypercohomologyInjective _
local instance strictFullCommonAdditive : (P (f h₀ h₁ hA hdet D hD)).Additive :=
  fullHypercohomologyPush _
local instance strictFullCommonInjective : (P (f h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  fullHypercohomologyInjective _
local instance strictCommonAdditive : (P (g h₀ h₁ hA hdet D hD)).Additive :=
  fullHypercohomologyPush _
local instance strictCommonInjective : (P (g h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  fullHypercohomologyInjective _
local instance strictFullSections : (Γ V).Additive := fullHypercohomologySections _
local instance strictFullCommonSections : (Γ (T h₀ h₁ hA hdet D hD)).Additive := fullHypercohomologySections _
local instance strictFullModificationSections : (Γ (Y h₀ h₁ hA hdet D hD)).Additive :=
  fullHypercohomologySections _

def witnessStrictFullOriginalHypercohomology :=
  hypercohomologyAlongPushforward (P (p h₀ h₁ hA hdet D hD))
    (Γ (Y h₀ h₁ hA hdet D hD)) (Γ V) (sheafPushforwardGlobalSectionsIso (p h₀ h₁ hA hdet D hD)) 5
    (witnessStrictOrdinaryOriginalFull h₀ h₁ hA hdet D hD hForm)

def witnessCommonFullOriginalHypercohomology :=
  hypercohomologyAlongPushforward (P (f h₀ h₁ hA hdet D hD))
    (Γ (T h₀ h₁ hA hdet D hD)) (Γ V) (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)) 5
    (v h₀ h₁ hA hdet D hD)

theorem witnessStrictFullOriginalHypercohomology_eq_common :
    witnessStrictFullOriginalHypercohomology h₀ h₁ hA hdet D hD hForm =
      (H (Y h₀ h₁ hA hdet D hD)).map (r h₀ h₁ hA hdet D hD hForm) ≫
      witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm) ≫
      witnessCommonFullOriginalHypercohomology h₀ h₁ hA hdet D hD := by
  let f₀ := f h₀ h₁ hA hdet D hD
  let g₀ := g h₀ h₁ hA hdet D hD
  let p₀ := p h₀ h₁ hA hdet D hD
  let r₀ := r h₀ h₁ hA hdet D hD hForm
  let b₀ := b h₀ h₁ hA hdet D hD hForm
  let v₀ := v h₀ h₁ hA hdet D hD
  let h := witnessOriginalFullToCompactZariski_factors_common h₀ h₁ hA hdet D hD
  have hc : witnessStrictOrdinaryOriginalFull h₀ h₁ hA hdet D hD hForm =
      additiveCochainPushforwardCompReindex h (r₀ ≫ b₀) v₀ := by
    unfold witnessStrictOrdinaryOriginalFull additiveCochainPushforwardCompReindex
    rw [Category.assoc]
    rfl
  unfold witnessStrictFullOriginalHypercohomology
  rw [hc,additiveHypercohomologyAlongPushforward_compReindex]
  have h' := hypercohomologyAlongPushforward_precomp (P g₀)
    (Γ (Y h₀ h₁ hA hdet D hD)) (Γ (T h₀ h₁ hA hdet D hD))
    (sheafPushforwardGlobalSectionsIso g₀) 5 r₀ b₀
  exact (congrArg (· ≫ witnessCommonFullOriginalHypercohomology h₀ h₁ hA hdet D hD) h').trans
    (Category.assoc _ _ _)

#print axioms witnessStrictFullOriginalHypercohomology_eq_common

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
