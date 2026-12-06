import MumfordUpstream.CubicSupportExcision

/-! Finite-point excision commutes with ordinary support restriction. -/

namespace MumfordUpstream.CubicSupportExcision

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAmbientTopology CubicRegularAmbient SupportedDerivedRestriction
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

private abbrev A : TopCat.{0} := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev U : Opens A := ambientRegularOpen
private abbrev O : Opens A := ambientComplement
private abbrev W : TopCat.{0} := TopCat.of U
private abbrev h : O ≤ U := ambientComplement_le_regularOpen
private abbrev S : Sh A ⥤ Sh A := sheafSectionsSupportedOutside A O
private abbrev T : Sh A ⥤ Sh A := sheafSectionsBetweenOpens A h

local instance supportAmbientDerived : HasDerivedCategory (Sh A) := HasDerivedCategory.standard _
local instance supportRegularDerived : HasDerivedCategory (Sh W) := HasDerivedCategory.standard _
local instance supportFunctorAdditive : S.Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]
local instance openAmbientPushforwardAdditive : (openRestrictionPushforward A U).Additive :=
  ⟨by intros; rfl⟩
local instance nestedFunctorAdditive : T.Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [sheafSectionsBetweenOpens,Preadditive.add_comp,Preadditive.comp_add]
local instance regularPushforwardAdditive : (TopCat.Sheaf.pushforward Ab U.inclusion').Additive :=
  ⟨by intros; rfl⟩

private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex A
private abbrev K : CochainComplex.Plus (Sh A) :=
  ⟨I,⟨0,SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A⟩⟩
local instance ambientStrictlyGE : K.obj.IsStrictlyGE 0 :=
  SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE A
private abbrev Q := DerivedCategory.Plus.Q (C := Sh A)
private abbrev t := DerivedCategory.Plus.TStructure.t (C := Sh A)
private abbrev r : S.mapCochainComplexPlus.obj K ⟶ T.mapCochainComplexPlus.obj K :=
  ⟨(nestedSupportRestrictionComplexShortComplex A h I).g⟩
private abbrev e := supportedRestrictionDerivedIso A h K 0 fun n =>
  @InjectiveFlasque.TopCat.injective_isFlasque A (I.X n)
    (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_injective A n)

/-- The normalized lower-support comparison commutes with the actual
restriction arrow from the ambient supported injective resolution. -/
theorem compactCubicSupportExcisionIso_inclusion :
    compactCubicSupportExcisionIso.hom ≫ (t.truncLEι 5).app _ =
      (t.truncLEι 5).app (Q.obj (S.mapCochainComplexPlus.obj K)) ≫ Q.map r ≫ e.hom := by
  let f := Q.map r ≫ e.hom
  have hf : compactCubicSupportExcisionIso.hom = (t.truncLE 5).map f := by
    change (t.truncLE 5).map (Q.map r) ≫ (t.truncLE 5).map e.hom = _
    exact ((t.truncLE 5).map_comp _ _).symm
  rw [hf]
  exact (t.truncLEι 5).naturality f

#print axioms compactCubicSupportExcisionIso_inclusion

end
end MumfordUpstream.CubicSupportExcision
