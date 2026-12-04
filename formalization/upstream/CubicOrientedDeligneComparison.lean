import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.CubicRegularDeligneOrientation

/-! # Comparing the intrinsic cubic Deligne complex with the normalized geometric support model -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicSupportExcision
open MumfordUpstream.CubicRegularDeligneOrientation MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.DerivedExactTruncation
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev ASh (T : TopCat.{0}) := T.Sheaf Ab
private abbrev X := ambientTop
private abbrev Z := compactWitnessTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop
private abbrev i := regularCubicInclusion
private abbrev k := U.inclusion'
private abbrev I : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev F := rationalSheafForget X
private abbrev G := rationalSheafForget W
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance qDerived (T : TopCat.{0}) : HasDerivedCategory (RationalSheaves T) := HasDerivedCategory.standard _
local instance aDerived (T : TopCat.{0}) : HasDerivedCategory (ASh T) := HasDerivedCategory.standard _
local instance aGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance qModuleDerived : HasDerivedCategory C := HasDerivedCategory.standard _
local instance pushforwardAdditive {T V : TopCat.{0}} (f : T ⟶ V) :
    (TopCat.Sheaf.pushforward Ab f).Additive where map_add := by intros; rfl

private abbrev t := DerivedCategory.Plus.TStructure.t (C := ASh X)
private abbrev L := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev R := (TopCat.Sheaf.pushforward Ab k).rightDerivedFunctorPlus
private abbrev D := (derivedRationalPushforward I).obj (compactWitnessDeligneComplex⟦(-2 : ℤ)⟧)

/-- The native supported injective model compares to the shifted closed
direct image of the intrinsic Deligne complex through the positive complex orientation. -/
def compactCubicOrientedAdditiveDeligneIso : L ≅ F.rightDerivedFunctorPlus.obj D := by
  let B := (rationalSheafPushforward i).obj (constantRationalSheaf cubicRegularTop)
  let T := (DerivedCategory.Plus.singleFunctor (RationalSheaves W) 2).obj B
  let a := rightDerivedSingleTransport G (Iso.refl (G.obj B)) 2
  let b := (rationalSheafForgetDerivedPushforwardIso k).app T
  let c := rightDerivedExactTruncLEIso F ((derivedRationalPushforward k).obj T) 5
  exact compactCubicSupportExcisionIso ≪≫ (t.truncLE 5).mapIso
    (R.mapIso (compactRegularOrientedSingleIso ≪≫ a.symm) ≪≫ b.symm) ≪≫
    c.symm ≪≫ F.rightDerivedFunctorPlus.mapIso rationalOpenSupportDeligneIso

/-- The oriented comparison on hypercohomology has the intrinsic cubic
intersection cohomology as its target, with the real normal degree shift. -/
def compactCubicOrientedModelHypercohomologyDeligneIso :
    (DerivedCategory.Plus.homologyFunctor Ab 6).obj (Γ.rightDerivedFunctorPlus.obj L) ≅
      UQ.obj compactWitnessIH4 :=
  ((DerivedCategory.Plus.homologyFunctor Ab 6).mapIso
    (Γ.rightDerivedFunctorPlus.mapIso (compactCubicOrientedAdditiveDeligneIso ≪≫
      compactCubicAdditiveModelDeligneIso.symm))) ≪≫ compactCubicModelHypercohomologyDeligneIso

#print axioms compactCubicOrientedAdditiveDeligneIso
#print axioms compactCubicOrientedModelHypercohomologyDeligneIso

end

end MumfordUpstream.CubicOrientedDeligneComparison
