import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.CubicRegularDeligneOrientation
import MumfordUpstream.CubicSupportExcisionNormalization
import MumfordUpstream.DerivedExactTruncationNaturality

/-! # Comparing the intrinsic cubic Deligne complex with the normalized geometric support model -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicSupportExcision
open MumfordUpstream.CubicRegularDeligneOrientation MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.DerivedExactTruncationNaturality
open MumfordUpstream.SupportedDerivedRestriction
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev ASh (T : TopCat.{0}) := T.Sheaf Ab
private abbrev X : TopCat.{0} := ambientTop
private abbrev Z : TopCat.{0} := compactWitnessTop
private abbrev U := ambientRegularOpen
private abbrev W : TopCat.{0} := ambientRegularTop
private abbrev i := regularCubicInclusion
private abbrev k := U.inclusion'
private abbrev I : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev F := rationalSheafForget X
private abbrev G := rationalSheafForget W
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance qDerived (T : TopCat.{0}) : HasDerivedCategory (RationalSheaves T) := HasDerivedCategory.standard _
local instance aDerived (T : TopCat.{0}) : HasDerivedCategory (ASh T) := HasDerivedCategory.standard _
local instance cubicOrientedAmbientDerived : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance cubicOrientedRegularDerived : HasDerivedCategory (ASh W) := HasDerivedCategory.standard _
local instance cubicOrientedAmbientRational : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance cubicOrientedRegularRational : HasDerivedCategory (RationalSheaves W) := HasDerivedCategory.standard _
local instance cubicOrientedClosedRational : HasDerivedCategory (RationalSheaves Z) := HasDerivedCategory.standard _
local instance aGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance qModuleDerived : HasDerivedCategory C := HasDerivedCategory.standard _
local instance pushforwardAdditive {T V : TopCat.{0}} (f : T ⟶ V) :
    (TopCat.Sheaf.pushforward Ab f).Additive where map_add := by intros; rfl
local instance regularDirectImageAdditive : (TopCat.Sheaf.pushforward Ab k).Additive :=
  ⟨by intros; rfl⟩
local instance ambientForgetAdditive : F.Additive := rationalSheafForgetAdditive X
local instance regularForgetAdditive : G.Additive := rationalSheafForgetAdditive W
local instance ambientGlobalAdditive : Γ.Additive := ⟨by intros; rfl⟩
local instance ambientForgetLimits : PreservesFiniteLimits F := by
  let : F.IsRightAdjoint := rationalSheafForgetRightAdjoint X
  infer_instance
local instance ambientForgetColimits : PreservesFiniteColimits F := by
  let : F.IsLeftAdjoint := rationalSheafForgetLeftAdjoint X
  infer_instance

private abbrev t := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev L := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev R := (TopCat.Sheaf.pushforward Ab k).rightDerivedFunctorPlus
private abbrev D := (derivedRationalPushforward I).obj (compactWitnessDeligneComplex⟦(-2 : ℤ)⟧)
private abbrev K := (rationalSheafPushforward i).obj (constantRationalSheaf cubicRegularTop)
private abbrev T := (DerivedCategory.Plus.singleFunctor (RationalSheaves W) 2).obj K
private abbrev M := (derivedRationalPushforward k).obj T
private abbrev e₀ := rightDerivedSingleTransport G (Iso.refl (G.obj K)) 2
private abbrev e₁ := (rationalSheafForgetDerivedPushforwardIso k).app T
/-- The regular supported direct image identifies with that of the
shifted rational constant line on the regular divisor. -/
def compactRegularSupportModelRationalIso :=
  R.mapIso (compactRegularOrientedSingleIso ≪≫ e₀.symm) ≪≫ e₁.symm

private abbrev v := compactRegularSupportModelRationalIso

private abbrev I₀ := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev K₀ : CochainComplex.Plus (ASh X) :=
  ⟨I₀, ⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X⟩⟩
local instance cubicOrientedStrictlyGE : K₀.obj.IsStrictlyGE 0 :=
  SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
local instance cubicOrientedInjective (n : ℤ) : Injective (I₀.X n) :=
  SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_injective X n
local instance cubicOrientedOpenAmbientAdditive : (openRestrictionPushforward X U).Additive :=
  ⟨by intros; rfl⟩
local instance cubicOrientedSupportedAdditive : (sheafSectionsSupportedOutside X ambientComplement).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]
local instance cubicOrientedNestedAdditive :
    (sheafSectionsBetweenOpens X ambientComplement_le_regularOpen).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [sheafSectionsBetweenOpens,Preadditive.add_comp,Preadditive.comp_add]
local instance regularOpenPullbackAdditive : (U.isOpenEmbedding.sheafPullback Ab).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X U
private abbrev p : (sheafSectionsSupportedOutside X ambientComplement).mapCochainComplexPlus.obj K₀ ⟶
    (sheafSectionsBetweenOpens X ambientComplement_le_regularOpen).mapCochainComplexPlus.obj K₀ :=
  ⟨(nestedSupportRestrictionComplexShortComplex X ambientComplement_le_regularOpen I₀).g⟩
private abbrev e := supportedRestrictionDerivedIso X ambientComplement_le_regularOpen K₀ 0
  (fun n => InjectiveFlasque.TopCat.injective_isFlasque X (I₀.X n))

/-- Restriction of the ambient support model to the regular ambient open,
regarded as a derived direct image back in the compact ambient. -/
abbrev compactAmbientSupportRegularRestriction := DerivedCategory.Plus.Q.map p ≫ e.hom

/-- The native supported injective model compares to the shifted closed
direct image of the intrinsic Deligne complex through the positive complex orientation. -/
def compactCubicOrientedAdditiveDeligneIso : L ≅ F.rightDerivedFunctorPlus.obj D := by
  let c := rightDerivedExactTruncLEIso F M 5
  exact compactCubicSupportExcisionIso ≪≫ (t.truncLE 5).mapIso v ≪≫ c.symm ≪≫
    F.rightDerivedFunctorPlus.mapIso rationalOpenSupportDeligneIso

/-- The full supported complex maps to the regular direct image through
the positive degree-two orientation of the regular supported model. -/
def compactAmbientSupportToRegularRational :
    compactCubicAdditiveSupportModel ⟶ F.rightDerivedFunctorPlus.obj M :=
  DerivedCategory.Plus.Q.map p ≫ e.hom ≫ v.hom

/-- The ambient readout first restricts the genuine supported cochains,
then applies the regular orientation. -/
theorem compactAmbientSupportToRegularRational_factor :
    compactAmbientSupportToRegularRational =
      compactAmbientSupportRegularRestriction ≫ compactRegularSupportModelRationalIso.hom :=
  (Category.assoc _ _ _).symm

/-- The oriented comparison intertwines the two ordinary inclusions before
taking global sections. -/
theorem compactCubicOrientedAdditiveDeligneIso_regular :
    compactCubicOrientedAdditiveDeligneIso.hom ≫
      F.rightDerivedFunctorPlus.map (rationalOpenSupportDeligneIso.inv ≫
        (DerivedCategory.Plus.TStructure.t.truncLEι 5).app M) =
    (t.truncLEι 5).app compactCubicAdditiveSupportModel ≫ compactAmbientSupportToRegularRational := by
  let FR := F.rightDerivedFunctorPlus
  let c := rightDerivedExactTruncLEIso F M 5
  let t₀ := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let b := rationalOpenSupportDeligneIso
  have hc : c.inv ≫ FR.map ((t₀.truncLEι 5).app M) = (t.truncLEι 5).app (FR.obj M) := by
    rw [← rightDerivedExactTruncLEIso_hom_comp_ι F M 5,c.inv_hom_id_assoc]
  have hb : FR.map b.hom ≫ FR.map (b.inv ≫ (t₀.truncLEι 5).app M) =
      FR.map ((t₀.truncLEι 5).app M) := by
    rw [← FR.map_comp,b.hom_inv_id_assoc]
  have hn : (t.truncLE 5).map v.hom ≫ (t.truncLEι 5).app (FR.obj M) =
      (t.truncLEι 5).app _ ≫ v.hom := (t.truncLEι 5).naturality v.hom
  change (compactCubicSupportExcisionIso.hom ≫ (t.truncLE 5).map v.hom ≫ c.inv ≫ FR.map b.hom) ≫
      FR.map (b.inv ≫ (t₀.truncLEι 5).app M) = _
  simp only [Category.assoc]
  rw [hb,hc,hn]
  rw [← Category.assoc]
  exact congrArg (· ≫ v.hom) compactCubicSupportExcisionIso_inclusion |>.trans
    (by simp only [Category.assoc]; rfl)

/-- The oriented comparison on hypercohomology has the intrinsic cubic
intersection cohomology as its target, with the real normal degree shift. -/
def compactCubicOrientedModelHypercohomologyDeligneIso :
    (DerivedCategory.Plus.homologyFunctor Ab 6).obj (Γ.rightDerivedFunctorPlus.obj L) ≅
      UQ.obj compactWitnessIH4 :=
  ((DerivedCategory.Plus.homologyFunctor Ab 6).mapIso
    (Γ.rightDerivedFunctorPlus.mapIso (compactCubicOrientedAdditiveDeligneIso ≪≫
      compactCubicAdditiveModelDeligneIso.symm))) ≪≫ compactCubicModelHypercohomologyDeligneIso

#print axioms compactCubicOrientedAdditiveDeligneIso
#print axioms compactCubicOrientedAdditiveDeligneIso_regular
#print axioms compactCubicOrientedModelHypercohomologyDeligneIso

end

end MumfordUpstream.CubicOrientedDeligneComparison
