import MumfordUpstream.DerivedDeligneImageAugmentation
import MumfordUpstream.DeligneConstantAugmentationRegular
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! # The closed direct image of the Deligne augmentation on its genuine regular stalks -/

namespace MumfordUpstream.DeligneImageRegularStalks

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.DerivedDeligneImageAugmentation MumfordUpstream.DeligneConstantAugmentation
open MumfordUpstream.DeligneConstantAugmentationRegular MumfordUpstream.RationalTopologicalDirectImage
open MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

local instance rationalHasDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (rationalSheafPushforward f).Additive where map_add := by intros; apply Sheaf.hom_ext; rfl

private abbrev H (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0

variable {U X Y : TopCat.{0}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)
  (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f) (d : ℕ)
include hf

/-- The ambient augmentation is an isomorphism in degree zero at the
image of every regular stalk of the closed Deligne image. -/
theorem deligneImageAugmentation_regular_stalk_isIso (hd : 1 ≤ d) (x : U) :
    IsIso ((rationalStalkFunctor (f (j x))).map
      ((H Y).map (deligneImageConstantAugmentation j hj f d hd))) := by
  let F := rationalSheafPushforward f
  let : PreservesFiniteLimits F := (rationalClosedPushforward_exact f hf).1
  let : PreservesFiniteColimits F := (rationalClosedPushforward_exact f hf).2
  let B := rationalStalkFunctor (f (j x))
  let v := deligneConstantAugmentation j hj d hd
  let a := (H Y).map (derivedConstantRestriction f)
  let b := (H Y).map ((derivedRationalPushforward f).map v)
  have h₁ : IsIso (B.map a) := derivedConstantRestriction_imageStalk_isIso f hf.isEmbedding.isInducing (j x)
  have h₂ : IsIso (B.map b) := by
    let e₁ := Functor.isoWhiskerRight (derivedExactCohomologyNatIso F 0) B
    let e₂ := Functor.isoWhiskerLeft (H X) (stalkRationalPushforwardIso f hf.isEmbedding.isInducing (j x))
    exact (NatIso.isIso_map_iff (e₁ ≪≫ e₂) v).mpr
      (deligneConstantAugmentation_regular_stalk_isIso j hj d hd x)
  change IsIso (B.map ((H Y).map (derivedConstantRestriction f ≫ (derivedRationalPushforward f).map v)))
  rw [(H Y).map_comp, B.map_comp]
  exact inferInstanceAs (IsIso (B.map a ≫ B.map b))

/-- The degree-zero closed Deligne image has zero stalks off the geometric closed image. -/
theorem deligneImageCohomology_zero_off (y : Y) (hy : y ∉ range f) :
    IsZero ((rationalStalkFunctor y).obj
      ((H Y).obj ((derivedRationalPushforward f).obj (deligneComplex j hj d)))) := by
  let F := rationalSheafPushforward f
  let : PreservesFiniteLimits F := (rationalClosedPushforward_exact f hf).1
  let : PreservesFiniteColimits F := (rationalClosedPushforward_exact f hf).2
  let D := deligneComplex j hj d
  let e := (rationalStalkFunctor y).mapIso ((derivedExactCohomologyNatIso F 0).app D)
  exact e.isZero_iff.mpr (closedPushforwardSheaf_stalk_isZero f hf ((H X).obj D) y hy)

#print axioms deligneImageAugmentation_regular_stalk_isIso
#print axioms deligneImageCohomology_zero_off

end

end MumfordUpstream.DeligneImageRegularStalks
