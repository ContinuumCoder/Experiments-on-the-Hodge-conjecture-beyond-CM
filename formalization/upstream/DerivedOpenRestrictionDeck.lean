import MumfordUpstream.OpenRestrictionPushforward
import Mumford.DeligneIntersectionNaturality
import OAI.AlgebraicTopology.Sheaf.OpenRestriction

/-! # The bounded-below derived restriction square for homeomorphisms -/

namespace MumfordUpstream.DerivedOpenRestrictionDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.OpenRestrictionPushforward MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

variable {X Y : TopCat.{0}} (e : X ≅ Y) (U : Opens Y)

private abbrev V := (Opens.map e.hom).obj U

/-- A homeomorphism identifies the inverse-image open with the given open. -/
def inverseImageOpenIso : TopCat.of (V e U) ≅ TopCat.of U where
  hom := inverseImageOpenMap e.hom U
  inv := by
    let g (x : U) : X := e.inv x.val
    have hg (x : U) : g x ∈ V e U := by
      change e.hom (e.inv x.val) ∈ U
      have h : e.hom (e.inv x.val) = x.val := ConcreteCategory.congr_hom e.inv_hom_id x.val
      exact h.symm ▸ x.property
    have hc : Continuous g := e.inv.hom.continuous.comp continuous_subtype_val
    exact TopCat.ofHom ⟨fun x => ⟨g x, hg x⟩, hc.subtype_mk hg⟩
  hom_inv_id := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom e.hom_inv_id x.val
  inv_hom_id := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom e.inv_hom_id x.val

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev RY := U.isOpenEmbedding.sheafPullback Ab
private abbrev RX := (V e U).isOpenEmbedding.sheafPullback Ab
private abbrev T := TopCat.Sheaf.pushforward Ab (inverseImageOpenMap e.hom U)

local instance pushforwardAdditive {A B : TopCat.{0}} (f : A ⟶ B) :
    (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

local instance pullbackAdditive (A : TopCat.{0}) (W : Opens A) :
    (W.isOpenEmbedding.sheafPullback Ab).Additive := OpenRestriction.TopCat.openSheafRestriction_additive A W

private def pushforwardEquivalence {A B : TopCat.{0}} (u : A ≅ B) : ASh A ≌ ASh B :=
  CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward Ab u.hom) (TopCat.Sheaf.pushforward Ab u.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) u.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) u.inv_hom_id))

/-- The canonical commutation of restriction and homeomorphic pushforward
continues to hold for the actual bounded-below derived functors. -/
def derivedOpenRestrictionPushforwardIso :
    (P e).rightDerivedFunctorPlus ⋙ (RY U).rightDerivedFunctorPlus ≅
      (RX e U).rightDerivedFunctorPlus ⋙ (T e U).rightDerivedFunctorPlus := by
  let : (T e U).IsEquivalence := (pushforwardEquivalence (inverseImageOpenIso e U)).isEquivalence_functor
  exact (rightDerivedCompositionIsoOfExact (P e) (RY U)).symm ≪≫
    rightDerivedNatIso (openRestrictionPushforwardIso e.hom U) ≪≫
    rightDerivedCompositionIsoOfExact (RX e U) (T e U)

#print axioms derivedOpenRestrictionPushforwardIso

end

end MumfordUpstream.DerivedOpenRestrictionDeck
