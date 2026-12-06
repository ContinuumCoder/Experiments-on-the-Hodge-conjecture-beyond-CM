import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain
import MumfordUpstream.HypercohomologyPushforwardFactorization

/-! On the common complement, the strict logarithmic lift and its relaxed
representative give the same ordinary holomorphic hypercohomology class. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := Sheaf (J X) Ab
private abbrev Γ₀ (X : TopCat.{0}) : S X ⥤ Ab := Sheaf.Γ (J X) Ab

local instance strictCommonDerivedAdditive : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance strictCommonDerivedSheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance strictCommonSections (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (J X) Ab).right_adjoint_additive

private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev T := TopCat.of (↥(Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward Ab (f h₀ h₁ hA hdet D hD)
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev R := (witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm).X₂
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm
private abbrev a := (CochainComplex.Plus.ι (S (Y h₀ h₁ hA hdet D hD))).map
  (witnessRegularToCompactLog h₀ h₁ hA hdet D hD hForm)

local instance strictCommonZariskiDerived :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab (Y h₀ h₁ hA hdet D hD)) := HasDerivedCategory.standard _
local instance strictCommonAnalyticDerived :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab (T h₀ h₁ hA hdet D hD)) := HasDerivedCategory.standard _
local instance strictCommonPushforwardAdditive : (P h₀ h₁ hA hdet D hD).Additive := ⟨by intros; rfl⟩
local instance strictCommonPushforwardPreservesInjectives : (P h₀ h₁ hA hdet D hD).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects (f h₀ h₁ hA hdet D hD)
local instance strictCommonAnalyticSections : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive :=
  strictCommonSections _
local instance strictCommonZariskiSections : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive :=
  strictCommonSections _

variable (c : R h₀ h₁ hA hdet D hD hForm ⟶
  (P h₀ h₁ hA hdet D hD).mapCochainComplexPlus.obj (L h₀ h₁ hA hdet D hD))

/-- Ordinary analytic realization of a strict logarithmic lift. -/
def witnessStrictCommonHypercohomology :=
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := strictCommonZariskiSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := strictCommonAnalyticSections h₀ h₁ hA hdet D hD
  hypercohomologyAlongPushforward (P h₀ h₁ hA hdet D hD) (Γ₀ (Y h₀ h₁ hA hdet D hD))
    (Γ₀ (T h₀ h₁ hA hdet D hD)) (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)) 5 c

/-- The same lift gives the same ordinary class after passage to the relaxed
representative. The normalization is checked on the ordinary exterior terms. -/
theorem witnessStrictCommonHypercohomology_eq_relaxed
    (hc : a h₀ h₁ hA hdet D hD hForm ≫ c.hom =
      witnessRegularAnalyticCochainMap h₀ h₁ hA hdet D hD) :
    witnessStrictCommonHypercohomology h₀ h₁ hA hdet D hD hForm c =
      (H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) ≫
        witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm) := by
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := strictCommonZariskiSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := strictCommonAnalyticSections h₀ h₁ hA hdet D hD
  rw [witnessStrictAnalyticCommonCochain_unique h₀ h₁ hA hdet D hD hForm c hc]
  exact hypercohomologyAlongPushforward_precomp (P h₀ h₁ hA hdet D hD) (Γ₀ (Y h₀ h₁ hA hdet D hD))
    (Γ₀ (T h₀ h₁ hA hdet D hD)) (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)) 5
    (t h₀ h₁ hA hdet D hD hForm) (b h₀ h₁ hA hdet D hD hForm)

#print axioms witnessStrictCommonHypercohomology_eq_relaxed

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
