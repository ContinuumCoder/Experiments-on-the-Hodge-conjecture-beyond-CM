import MumfordUpstream.ComplexLocalizationRelativeTarget
import MumfordUpstream.OrdinaryLocalizationInjectiveBoundary

/-! Ordinary localization on derived global sections is the literal
ordinary Betti connecting on the same open pair. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.RelativeOpenDeRhamCone
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance relativeConnectingSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance relativeConnectingGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance relativeConnectingGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
private abbrev T := ordinaryLocalizationTriangle
private abbrev S := ordinaryLocalizationCochainSequence
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 5
private abbrev W (X : TopCat.{0}) (U : Opens X) := relativeOpenSubspace (U : Set X) (⊤ : Opens X)
private abbrev r (X : TopCat.{0}) (U : Opens X) :=
  relativeCochainSequence C (TopCat.of (⊤ : Opens X)) (W X U)

variable (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (U : Opens X)

/-- Once the ordinary class on the complement uses the actual open
cochain comparison, derived localization has the usual positive sign. -/
theorem ordinaryLocalizationRelativeConnecting
    (hO : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (S X U).X₃))
    (a : UC.obj ((r X U).X₃.homology 5) ⟶ (G X).obj (T X U).obj₂)
    (ha : a ≫ (G X).map (additiveLocalizationArrowIso X U).inv.right ≫
      (additiveDerivedSectionsCochainReadout (Γ X) (S X U).X₃ hO 5).hom =
        (complexOrdinaryCohomologyExtendIso (r X U).X₃ 5).hom ≫
          homologyMap (relativeTopSingularSequenceMap X U).τ₃ 5 ≫
            homologyMap (singularToInjectiveSupportSequenceMap X U).τ₃ 5) :
    a ≫ (G X).map (T X U).mor₂ =
      UC.map (relativeCohomologyConnecting C (TopCat.of (⊤ : Opens X)) (W X U) 5) ≫
        (relativeBettiToOrdinaryLocalizationGlobal X U 5).hom := by
  let hI := ordinaryLocalizationSupportedSectionsUnit_isIso X U
  let k := (ordinaryLocalizationGlobalShiftIso X U 5).hom
  let d := (additiveDerivedSectionsCochainReadout (Γ X) (relativeSupportComplex X U) hI 6).hom
  let δ := UC.map (relativeCohomologyConnecting C (TopCat.of (⊤ : Opens X)) (W X U) 5)
  have hL := ordinaryLocalizationBoundary_globalSections X U hO
  have hR := relativeBettiToOrdinaryLocalizationGlobal_readout X U hI
  have h := complexOrdinaryRelativeConnecting_toInjective X U 5
  apply (cancel_mono (k ≫ d)).mp
  change (a ≫ (G X).map (T X U).mor₂) ≫ k ≫ d =
    (δ ≫ (relativeBettiToOrdinaryLocalizationGlobal X U 5).hom) ≫ k ≫ d
  simp only [Category.assoc]
  erw [hL,hR,reassoc_of% ha]
  exact h.symm

#print axioms ordinaryLocalizationRelativeConnecting

end
end MumfordUpstream.ComplexSupportInjective
