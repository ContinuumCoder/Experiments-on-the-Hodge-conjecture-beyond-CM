import MumfordUpstream.CubicSupportRegularUniqueness
import MumfordUpstream.CubicGeometricSupportTruncation
import MumfordUpstream.CubicRegularDeligneOrientation

/-! # The compact support truncation's geometric deck action is detected on its regular normal line -/

namespace MumfordUpstream.CubicSupportRegularDeckLift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSupportRegularUniqueness
open MumfordUpstream.CubicGeometricSupportTruncation MumfordUpstream.CubicRegularDeligneOrientation
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.SupportedInjectiveCohomologyDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev W := ambientRegularTop
private abbrev U := ambientRegularOpen
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
local instance sheafDerived (T : TopCat.{0}) : HasDerivedCategory (AS T) := HasDerivedCategory.standard _
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev R := U.isOpenEmbedding.sheafPullback Ab
local instance P_additive : P.Additive where map_add := by intros; rfl
local instance R_additive : R.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U

private abbrev t := DerivedCategory.Plus.TStructure.t (C := AS X)
private abbrev T := (t.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev d := compactGeometricSupportTruncationDeck 5
private abbrev H := R.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (AS W) 2

private theorem regularSupportTruncation_pure : ∃ B : AS W,
    Nonempty (R.rightDerivedFunctorPlus.obj T ≅ (DerivedCategory.Plus.singleFunctor (AS W) 2).obj B) := by
  let L : CochainComplex.Plus (AS X) := ⟨supportedInjectiveComplex X ambientComplement, ⟨0, inferInstance⟩⟩
  let u := R.rightDerivedFunctorPlusUnit.app L
  let v := rightDerivedExactTruncLEIso R compactCubicAdditiveSupportModel 5
  let s := DerivedCategory.Plus.TStructure.t (C := AS W)
  let e := (@asIso _ _ _ _ u (isIso_rightDerivedUnit_of_exact R L)).symm ≪≫ compactRegularOrientedSingleIso
  let B := (rationalSheafForget W).obj ((rationalSheafPushforward regularCubicInclusion).obj
    (constantRationalSheaf cubicRegularTop))
  let M := (DerivedCategory.Plus.singleFunctor (AS W) 2).obj B
  let : M.IsLE 2 := inferInstance
  let : M.IsLE 5 := s.isLE_of_le M 2 5 (by decide)
  have hM : IsIso ((s.truncLEι 5).app M) := (s.isLE_iff_isIso_truncLEι_app 5 M).1 inferInstance
  exact ⟨B, ⟨v ≪≫ (s.truncLE 5).mapIso e ≪≫ (@asIso _ _ _ _ ((s.truncLEι 5).app M) hM)⟩⟩

/-- For the actual compact support truncation, an oriented comparison with
another object is equivariant whenever its genuine regular degree-two square commutes. -/
theorem geometricSupportDeck_of_regular {L : DerivedCategory.Plus (AS X)} (e : T ≅ L)
    (b : L ≅ P.rightDerivedFunctorPlus.obj L)
    (h : H.map (e.hom ≫ b.hom) = H.map (d.hom ≫ P.rightDerivedFunctorPlus.map e.hom)) :
    e.hom ≫ b.hom = d.hom ≫ P.rightDerivedFunctorPlus.map e.hom := by
  let j := P.rightDerivedFunctorPlus.mapIso e.symm ≪≫ d.symm
  obtain ⟨B, ⟨s⟩⟩ := regularSupportTruncation_pure
  apply (cancel_mono j.hom).mp
  apply compactCubicSupportTrunc_hom_ext_of_regularH2 s
  change H.map ((e.hom ≫ b.hom) ≫ j.hom) =
    H.map ((d.hom ≫ P.rightDerivedFunctorPlus.map e.hom) ≫ j.hom)
  exact (H.map_comp _ _).trans ((congrArg (· ≫ H.map j.hom) h).trans (H.map_comp _ _).symm)

#print axioms geometricSupportDeck_of_regular

end

end MumfordUpstream.CubicSupportRegularDeckLift
