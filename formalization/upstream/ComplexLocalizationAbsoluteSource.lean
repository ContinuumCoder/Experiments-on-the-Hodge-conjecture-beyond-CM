import MumfordUpstream.ComplexLocalizationOpenReadout
import MumfordUpstream.ComplexAbsoluteInjectiveBetti

/-! The absolute source of the ordinary localization boundary is
normalized by the usual singular cochains of the complement. -/

namespace MumfordUpstream.ComplexLocalizationAbsoluteSource

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexAbsoluteInjectiveBetti
open MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.FlasqueSectionTruncation
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance localizationAbsoluteGroupDerived : HasDerivedCategory Ab :=
  HasDerivedCategory.standard _
local instance localizationAbsoluteSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance localizationAbsoluteΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev B (X : TopCat.{0}) (n : ℤ) := G X ⋙ H n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev S {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev I (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X,⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev a (X : TopCat.{0}) := (Q X).map
  (show MumfordUpstream.ComplexSingularSupportDerived.complexSingularConstantComplex X ⟶ I X from
    ⟨constantAugmentation X⟩)
private abbrev c (X : TopCat.{0}) (U : Opens X) :
    restrictedAmbientOpenComplex X U ⟶ directImageOpenInjectiveComplex X U :=
  ⟨ambientRestrictionDirectImageComparison X U⟩

/-- The usual complex Betti class of the complement is the absolute
input to the localization triangle. -/
def complexBettiToLocalizationOpen (X : TopCat.{0}) (U : Opens X)
    [LocallyPathConnectedSpace (S U)] [StronglyLocallyContractibleSpace (S U)] [MetrizableSpace (S U)] (n : ℕ) :
    UC.obj (Basic.singularCohomology C (TopCat.of (⊤ : Opens (S U))) n) ≅
      (B X n).obj (ordinaryLocalizationTriangle X U).obj₂ :=
  complexBettiToLocallyConstant (S U) n ≪≫
    (B (S U) n).mapIso (complexConstantDerivedLocallyConstantIso (S U)).symm ≪≫
    (H n).mapIso (ordinaryLocalizationOpenGlobalIso X U).symm

private theorem openRestrictedAmbient_bound (X : TopCat.{0}) (U : Opens X) :
    (restrictedAmbientOpenComplex X U).obj.IsStrictlyGE 0 := by
  let F := openRestrictionPushforward X U
  let : F.Additive := ⟨by intros; rfl⟩
  change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj (I X).obj) 0
  infer_instance

private theorem Iflasque (X : TopCat.{0}) (n : ℤ) : ((I X).obj.X n).IsFlasque :=
  @InjectiveFlasque.TopCat.injective_isFlasque X ((I X).obj.X n) (complexConstantInjectiveComplex_injective X n)

/-- After the normalized opening of the derived target, the absolute
class is computed in the independently augmented injective complex on
the complement. -/
theorem complexBettiToLocalizationOpen_injective (X : TopCat.{0}) (U : Opens X)
    [LocallyPathConnectedSpace (S U)] [StronglyLocallyContractibleSpace (S U)] [MetrizableSpace (S U)] (n : ℕ) :
    let Y := S U
    let J := restrictedAmbientOpenComplex X U
    let e := (B X n).map (additiveLocalizationArrowIso X U).inv.right
    let r := @sectionComparison X J (n : ℤ) 0 (openRestrictedAmbient_bound X U)
      (restrictedAmbientOpenComplex_flasque X U)
    let b := homologyMap (((Γ X).mapCochainComplexPlus.map (c X U)).hom) (n : ℤ)
    let s := @sectionComparison Y (I Y) (n : ℤ) 0 (complexConstantInjectiveComplex_isStrictlyGE Y) (Iflasque Y)
    let q : absoluteAdditiveSingularComplex Y ℂ ⟶ I Y := ⟨complexSingularToInjective Y⟩
    (complexBettiToLocalizationOpen X U n).hom ≫ e ≫ r.hom ≫ b =
    (complexBettiToAdditiveSingular Y n).hom ≫ (B Y n).map ((Q Y).map q) ≫ s.hom := by
  intro Y J e r b s q
  let u := complexBettiToLocallyConstant Y n
  let v := (B Y n).mapIso (complexConstantDerivedLocallyConstantIso Y)
  let t := (H n).mapIso (ordinaryLocalizationOpenGlobalIso X U)
  have h₀ : t.hom ≫ (B Y n).map (a Y) ≫ s.hom = e ≫ r.hom ≫ b :=
    ordinaryLocalizationOpenGlobalIso_injective X U n
  have h₁ : u.hom ≫ v.inv ≫ (B Y n).map (a Y) =
      (complexBettiToAdditiveSingular Y n).hom ≫ (B Y n).map ((Q Y).map q) :=
    complexLocallyConstantBetti_injective Y n
  change (u.hom ≫ v.inv ≫ t.inv) ≫ e ≫ r.hom ≫ b = _
  calc
    _ = u.hom ≫ v.inv ≫ t.inv ≫ (t.hom ≫ (B Y n).map (a Y) ≫ s.hom) := by
      rw [h₀]
      simp only [Category.assoc]
    _ = (u.hom ≫ v.inv ≫ (B Y n).map (a Y)) ≫ s.hom := by
      simp only [Category.assoc,t.inv_hom_id_assoc]
    _ = _ := congrArg (· ≫ s.hom) h₁

#print axioms complexBettiToLocalizationOpen_injective

end
end MumfordUpstream.ComplexLocalizationAbsoluteSource
