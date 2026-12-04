import MumfordUpstream.CubicInjectiveOrientationDeck
import MumfordUpstream.CubicRegularSupportLine
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! # The normalized degree-two comparison on the smooth part of the cubic -/

namespace MumfordUpstream.CubicRegularInjectiveOrientation

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicRegularSupportLine
open MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicInjectiveOrientationDeck MumfordUpstream.SupportedInjectiveCohomologyDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev X := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop
private abbrev O := ambientComplement
private abbrev k := U.inclusion'
private abbrev i := regularCubicInclusion
private abbrev P := U.isOpenEmbedding.sheafPullback Ab
private abbrev R := TopCat.Sheaf.pullback C k
private abbrev RF := rationalSheafForget W
private abbrev AF := rationalSheafForget X
private abbrev H := ambientDivisorCohomologySheaf 2
private abbrev F := (rationalSheafPushforward i).obj (constantRationalSheaf cubicRegularTop)
private abbrev A := constantRationalSheaf X
private abbrev I := supportedInjectiveComplex X O

local instance P_additive : P.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U

private abbrev IP := (P.mapHomologicalComplex (.up ℤ)).obj I
private abbrev m := (I.sc (2 : ℤ)).mapHomologyIso P
private abbrev s := U.isOpenEmbedding.sheafPullbackIso C
private abbrev v := compactRelativeToSupportedInjectiveCohomologySheafIso 2

/-- The degree-two cohomology of the restricted supported resolution is the
constant sheaf on the regular cubic, pushed forward to the regular ambient open. -/
def compactRegularInjectiveOrientationIso : RF.obj F ≅ IP.homology 2 :=
  RF.mapIso compactCubicRegularSupportLineIso ≪≫ RF.mapIso (s.app H) ≪≫ P.mapIso v ≪≫ m.symm

/-- Its orientation is the actual local normal class of the cubic divisor,
normalized by restriction of the rational constant class. -/
theorem compactRegularInjectiveOrientationIso_comm :
    RF.map regularSourceRestriction ≫ compactRegularInjectiveOrientationIso.hom =
      RF.map (s.app A).hom ≫ P.map compactSupportedInjectiveOrientation ≫ m.inv := by
  let a := RF.map regularSourceRestriction
  let b := RF.map compactCubicRegularSupportLineIso.hom
  let c := RF.map (s.app H).hom
  let d := RF.map (s.app A).hom
  let e := RF.map (R.map compactCubicOrientationMap)
  let f := P.map (AF.map compactCubicOrientationMap)
  let g := P.map v.hom
  have h₁ : a ≫ b = e :=
    (RF.map_comp _ _).symm.trans (congrArg RF.map compactCubicRegularSupportLineIso_comm)
  have h₂ : e ≫ c = d ≫ f := by
    have h := s.hom.naturality compactCubicOrientationMap
    exact (RF.map_comp _ _).symm.trans ((congrArg RF.map h).trans (RF.map_comp _ _))
  have h₃ : f ≫ g = P.map compactSupportedInjectiveOrientation := by
    rw [← P.map_comp]
    change P.map (AF.map compactCubicOrientationMap ≫ v.hom) = _
    rfl
  change a ≫ (b ≫ c ≫ g ≫ m.inv) = d ≫ P.map compactSupportedInjectiveOrientation ≫ m.inv
  calc
    _ = (a ≫ b) ≫ c ≫ g ≫ m.inv := (Category.assoc _ _ _).symm
    _ = (e ≫ c) ≫ g ≫ m.inv := (congrArg (· ≫ c ≫ g ≫ m.inv) h₁).trans (Category.assoc _ _ _).symm
    _ = d ≫ (f ≫ g) ≫ m.inv := (congrArg (· ≫ g ≫ m.inv) h₂).trans (by simp only [Category.assoc])
    _ = _ := congrArg (fun v => d ≫ v ≫ m.inv) h₃

#print axioms compactRegularInjectiveOrientationIso
#print axioms compactRegularInjectiveOrientationIso_comm

end

end MumfordUpstream.CubicRegularInjectiveOrientation
