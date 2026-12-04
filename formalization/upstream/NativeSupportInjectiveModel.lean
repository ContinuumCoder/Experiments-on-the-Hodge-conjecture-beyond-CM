import MumfordUpstream.RationalSupportArrow
import MumfordUpstream.DerivedExactTruncation
import Mumford.AmbientSupportTruncation
import MumfordUpstream.NativeSupportTriangle

/-! # The native rational support complex in the additive injective model -/

namespace MumfordUpstream.NativeSupportInjectiveModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.RationalSupportArrow MumfordUpstream.LocalSupportInjective
open MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.NativeSupportTriangle
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev resolution (X : TopCat.{0}) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)
private abbrev plusResolution (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨resolution X, ⟨0, inferInstance⟩⟩

/-- The bounded-below derived object of the actual supported injective resolution. -/
abbrev supportedInjectiveModel (X : TopCat.{0}) (U : Opens X) : DerivedCategory.Plus (ASh X) :=
  (Q X).obj ((sheafSectionsSupportedOutside X U).mapCochainComplexPlus.obj (plusResolution X))

private abbrev SES (X : TopCat.{0}) (U : Opens X) :=
  DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U (resolution X)

set_option maxHeartbeats 1200000 in
/-- The underlying additive object of the native rational support complex is computed
by the actual supported injective resolution. This comparison uses the normalized
restriction arrow and the corresponding distinguished triangles. -/
def rationalSupportInjectiveModelForgetIso (X : TopCat.{0}) (U : Opens X) :
    (rationalSheafForget X).rightDerivedFunctorPlus.obj (rationalSupportSheafComplex U.inclusion') ≅
      supportedInjectiveModel X U := by
  let i := DerivedCategory.Plus.ι (C := ASh X)
  let A := i.mapTriangle.obj (rationalSupportForgottenTriangle U.inclusion')
  let S := SES X U
  let hS := supportedInjectiveResolutionShortExact X U
  let B := DerivedCategory.triangleOfSES hS
  let e := rationalSupportForgetArrowIso U.inclusion' ≪≫
    (additiveExtendedRestrictionArrowIso X U).symm ≪≫ (additiveLocalizationArrowIso X U).symm
  let e₂ := i.mapIso (Arrow.leftFunc.mapIso e)
  let e₃ := i.mapIso (Arrow.rightFunc.mapIso e)
  have hA : A ∈ distTriang _ := i.map_distinguished _ (rationalSupportForgottenTriangle_distinguished U.inclusion')
  have hB : B ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished hS
  have he : A.rotate.mor₁ ≫ e₃.hom = e₂.hom ≫ B.rotate.mor₁ := by
    change i.map _ ≫ i.map e.hom.right = i.map e.hom.left ≫ i.map _
    rw [← i.map_comp, ← i.map_comp]
    exact congrArg i.map e.hom.w.symm
  let u := isoTriangleOfIso₁₂ A.rotate B.rotate (rot_of_distTriang _ hA) (rot_of_distTriang _ hB) e₂ e₃ he
  exact i.preimageIso ((Triangle.π₁).mapIso ((rotate _).preimageIso u))

/-- The same normalized model computes the underlying additive lower truncation. -/
def rationalSupportTruncationInjectiveModelForgetIso (X : TopCat.{0}) (U : Opens X) (n : ℤ) :
    (rationalSheafForget X).rightDerivedFunctorPlus.obj (rationalSupportTruncation U.inclusion' n) ≅
      (DerivedCategory.Plus.TStructure.t.truncLE (n - 1)).obj (supportedInjectiveModel X U) :=
  rightDerivedExactTruncLEIso (rationalSheafForget X) (rationalSupportSheafComplex U.inclusion') (n - 1) ≪≫
    (DerivedCategory.Plus.TStructure.t.truncLE (n - 1)).mapIso (rationalSupportInjectiveModelForgetIso X U)

#print axioms rationalSupportInjectiveModelForgetIso
#print axioms rationalSupportTruncationInjectiveModelForgetIso

end

end MumfordUpstream.NativeSupportInjectiveModel
