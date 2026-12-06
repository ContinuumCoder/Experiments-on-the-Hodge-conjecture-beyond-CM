import MumfordUpstream.CubicWitnessFilteredGlobalPole
import MumfordUpstream.CubicWitnessNativePoleCommonBetti
import MumfordUpstream.LastTermHypercohomologyPushforward
import MumfordUpstream.AdditiveHolomorphicBettiReadout
import MumfordUpstream.CubicAmbientSeparation

/-! Map the relaxed pole class to the additive hypercohomology of the
actual analytic common complement and retain its global representative. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := Sheaf (J X) Ab
private abbrev Γ₀ (X : TopCat.{0}) : S X ⥤ Ab := Sheaf.Γ (J X) Ab

local instance relaxedDerivedOpenAdditive : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance relaxedDerivedOpenSheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance relaxedDerivedOpenSections (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (J X) Ab).right_adjoint_additive

private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD).toTopCat
private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(W h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)

local instance relaxedDerivedOpenAnalyticSheaf :
    HasDerivedCategory.{1} (TopCat.Sheaf Ab (T h₀ h₁ hA hdet D hD)) :=
  HasDerivedCategory.standard _
local instance relaxedDerivedOpenAnalyticUnderlyingSheaf : HasDerivedCategory.{1} (S (T h₀ h₁ hA hdet D hD)) :=
  HasDerivedCategory.standard _
local instance relaxedDerivedOpenAnalyticSections : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive :=
  (constantSheafΓAdj (J (T h₀ h₁ hA hdet D hD)) Ab).right_adjoint_additive
local instance relaxedDerivedOpenZariskiSheaf : HasDerivedCategory.{1} (TopCat.Sheaf Ab (Y h₀ h₁ hA hdet D hD)) :=
  HasDerivedCategory.standard _
local instance relaxedDerivedOpenZariskiSections : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive :=
  (constantSheafΓAdj (J (Y h₀ h₁ hA hdet D hD)) Ab).right_adjoint_additive

/-- The analytic complement maps to the actual Zariski compact
modification via analytification followed by the open immersion. -/
def witnessCommonComplementToZariski : T h₀ h₁ hA hdet D hD ⟶ Y h₀ h₁ hA hdet D hD :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩ ≫
    Analytification.Base.analytificationMap (U h₀ h₁ hA hdet D hD) ≫
    (witnessModificationComplementInclusion h₀ h₁ hA hdet D hD).left.base

private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward Ab (f h₀ h₁ hA hdet D hD)
private abbrev e := sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev B := (SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf).obj
  (M h₀ h₁ hA hdet D hD)
private abbrev σ := (Sheaf.ΓNatIsoSheafSections (J (Y h₀ h₁ hA hdet D hD)) Ab isTerminalTop).app
  (B h₀ h₁ hA hdet D hD)

local instance relaxedDerivedOpenPushforwardAdditive : (P h₀ h₁ hA hdet D hD).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl
local instance relaxedDerivedOpenPreservesInjectives : (P h₀ h₁ hA hdet D hD).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects (f h₀ h₁ hA hdet D hD)

variable (b : twoTerm (d h₀ h₁ hA hdet D hD hForm) 5 ⟶
  (P h₀ h₁ hA hdet D hD).mapCochainComplexPlus.obj (L h₀ h₁ hA hdet D hD))

/-- Realization of the relaxed complex through the actual direct image of
the analytic common open. -/
def witnessRelaxedOpenHypercohomology :=
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenZariskiSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenAnalyticSections h₀ h₁ hA hdet D hD
  hypercohomologyAlongPushforward (P h₀ h₁ hA hdet D hD) (Γ₀ (Y h₀ h₁ hA hdet D hD))
    (Γ₀ (T h₀ h₁ hA hdet D hD)) (e h₀ h₁ hA hdet D hD) 5 b

private abbrev H₅ := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev Q := DerivedCategory.Plus.Q (C := Ab)

/-- The global representative in the target before taking derived sections. -/
def witnessRelaxedOpenOrdinaryCochain :=
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenZariskiSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenAnalyticSections h₀ h₁ hA hdet D hD
  (Mumford.DerivedSingleUnit.mapSingleIso (Γ₀ (Y h₀ h₁ hA hdet D hD))
    (B h₀ h₁ hA hdet D hD) 5).inv ≫
    globalCochainAlongPushforward (P h₀ h₁ hA hdet D hD) (Γ₀ (Y h₀ h₁ hA hdet D hD))
      (Γ₀ (T h₀ h₁ hA hdet D hD)) (e h₀ h₁ hA hdet D hD)
      (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 ≫ b)

def witnessRelaxedOpenOrdinaryRepresentative :=
  ((DerivedCategory.singleFunctorCompHomologyFunctorIso Ab 5).app
    ((Γ₀ (Y h₀ h₁ hA hdet D hD)).obj (B h₀ h₁ hA hdet D hD))).inv ≫
  H₅.map (Q.map (witnessRelaxedOpenOrdinaryCochain h₀ h₁ hA hdet D hD hForm b))

/-- The very same strict residue lift is represented on the analytic common
open by the global relaxed section chosen before restricting. -/
theorem witnessStrictLogF3_globalPole_onCommonOpen
    (z : (H (X h₀ h₁ hA hdet D hD) 4).obj (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm)) :
    ∃ (w : (H (Y h₀ h₁ hA hdet D hD) 5).obj (R h₀ h₁ hA hdet D hD hForm).X₂)
      (s : Γ(M h₀ h₁ hA hdet D hD,⊤)),
      (H (Y h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w =
        witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm z ∧
      witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm b
        ((H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) w) =
      H₅.map ((Γ₀ (T h₀ h₁ hA hdet D hD)).rightDerivedFunctorPlusUnit.app
        (L h₀ h₁ hA hdet D hD))
        (witnessRelaxedOpenOrdinaryRepresentative h₀ h₁ hA hdet D hD hForm b
          ((σ h₀ h₁ hA hdet D hD).inv s)) := by
  obtain ⟨w,s,hw,hs⟩ := witnessStrictLogF3_has_globalPoleRepresentative h₀ h₁ hA hdet D hD hForm z
  refine ⟨w,s,hw,?_⟩
  rw [← hs]
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenZariskiSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedOpenAnalyticSections h₀ h₁ hA hdet D hD
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).IsRightAdjoint :=
    (constantSheafΓAdj (J (Y h₀ h₁ hA hdet D hD)) Ab).isRightAdjoint
  letI : PreservesFiniteLimits (Γ₀ (Y h₀ h₁ hA hdet D hD)) := inferInstance
  let m := lastTermGlobalSectionsMap_alongPushforward (P h₀ h₁ hA hdet D hD)
    (Γ₀ (Y h₀ h₁ hA hdet D hD)) (Γ₀ (T h₀ h₁ hA hdet D hD))
    (e h₀ h₁ hA hdet D hD) (d h₀ h₁ hA hdet D hD hForm) 5 b
  exact ConcreteCategory.congr_hom m ((σ h₀ h₁ hA hdet D hD).inv s)

#print axioms witnessStrictLogF3_globalPole_onCommonOpen

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
