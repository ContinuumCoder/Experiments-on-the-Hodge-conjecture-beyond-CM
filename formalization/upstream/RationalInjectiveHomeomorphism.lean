import Mumford.DeligneIntersectionNaturality
import MumfordUpstream.IntegerResolutionAugmentation

/-! Pushforward of the chosen ordinary injective resolution along an
actual homeomorphism, with its augmentation in degree zero. -/

namespace MumfordUpstream.RationalInjectiveHomeomorphism

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev P {X Y : TopCat.{0}} (e : X ≅ Y) := rationalSheafPushforward e.hom

local instance {X Y : TopCat.{0}} (e : X ≅ Y) : (P e).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor

local instance {X Y : TopCat.{0}} (e : X ≅ Y) : (P e).Additive where
  map_add := by intros; rfl

local instance {X Y : TopCat.{0}} (e : X ≅ Y) : (P e).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_isEquivalence

private abbrev E {X Y : TopCat.{0}} (e : X ≅ Y) (A : RationalSheaves X) :=
  (singleMapHomologicalComplex (P e) (.up ℕ) 0).app A

/-- The ordinary chosen resolution pushed to the other side of an
actual homeomorphism. -/
def pushforwardInjectiveResolution {X Y : TopCat.{0}} (e : X ≅ Y)
    {A : RationalSheaves X} (I : InjectiveResolution A) : InjectiveResolution ((P e).obj A) := by
  let F := (P e).mapHomologicalComplex (.up ℕ)
  let L := F.obj I.cocomplex
  let f := (E e A).inv ≫ F.map I.ι
  have : QuasiIso (F.map I.ι) := quasiIso_map_of_preservesHomology I.ι (P e)
  refine ⟨L,?_,f,?_⟩
  · intro n
    change Injective ((P e).obj (I.cocomplex.X n))
    infer_instance
  · dsimp only [f]
    infer_instance

theorem pushforwardInjectiveResolution_aug_zero {X Y : TopCat.{0}} (e : X ≅ Y)
    {A : RationalSheaves X} (I : InjectiveResolution A) :
    (pushforwardInjectiveResolution e I).ι.f 0 = (P e).map (I.ι.f 0) := by
  change ((E e A).inv ≫ ((P e).mapHomologicalComplex (.up ℕ)).map I.ι).f 0 = _
  rw [comp_f, Iso.app_inv, singleMapHomologicalComplex_inv_app_self]
  change (singleObjXSelf (.up ℕ) 0 ((P e).obj A)).hom ≫
    (P e).map ((singleObjXSelf (.up ℕ) 0 A).inv) ≫ (P e).map (I.ι.f 0) = _
  simp

#print axioms pushforwardInjectiveResolution_aug_zero

end
end MumfordUpstream.RationalInjectiveHomeomorphism
