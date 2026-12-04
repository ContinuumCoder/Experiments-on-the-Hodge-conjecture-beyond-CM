import MumfordUpstream.RationalDirectImageOpenBaseChange
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Rational sheafification commutes with restriction along an open
embedding, with its actual presheaf restriction functor. -/

namespace MumfordUpstream.RationalOpenSheafification

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev Q := ModuleCat.{0} ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance rationalOpenSheafification (X : TopCat.{0}) : HasSheafify (J X) Q := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget Q) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable {X Y : TopCat.{0}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)

abbrev rationalOpenPullback : RationalSheaves X ⥤ RationalSheaves Y :=
  restrict Q hf

abbrev openPresheafRestriction : X.Presheaf Q ⥤ Y.Presheaf Q :=
  (Functor.whiskeringLeft (Opens Y)ᵒᵖ (Opens X)ᵒᵖ Q).obj hf.functor.op

private abbrev push := TopCat.Presheaf.pushforward Q f
private abbrev sheafify (X : TopCat.{0}) := presheafToSheaf (J X) Q
private abbrev underlying (X : TopCat.{0}) := sheafToPresheaf (J X) Q

def openPresheafRestrictionAdjunction : openPresheafRestriction hf ⊣ push (f := f) :=
  ((hf.isOpenMap.adjunction).op).whiskerLeft Q

instance rationalOpenPullback_additive : (rationalOpenPullback hf).Additive where
  map_add := rfl

instance rationalOpenPullback_preservesFiniteLimits : PreservesFiniteLimits (rationalOpenPullback hf) := by
  let R := rationalOpenPullback hf
  let F := sheafToPresheaf (Opens.grothendieckTopology Y) Q
  let G := sheafToPresheaf (Opens.grothendieckTopology X) Q
  let E := (Functor.whiskeringLeft _ _ Q).obj hf.functor.op
  have : PreservesFiniteLimits (R ⋙ F) := by
    change PreservesFiniteLimits (G ⋙ E)
    exact comp_preservesFiniteLimits G E
  constructor
  intro K _ _
  let hF : ReflectsLimitsOfShape K F := inferInstance
  exact @preservesLimitsOfShape_of_reflects_of_preserves _ _ _ _ _ _ _ _ R F inferInstance hF

instance rationalOpenPullback_preservesFiniteColimits : PreservesFiniteColimits (rationalOpenPullback hf) := by
  let : (rationalOpenPullback hf).IsLeftAdjoint := (restrictPushforwardAdjunction Q hf).isLeftAdjoint
  infer_instance

private abbrev toRestrictedSheafAdjunction :=
  (openPresheafRestrictionAdjunction hf).comp (sheafificationAdjunction (J Y) Q)

private abbrev restrictSheafAdjunction :=
  (sheafificationAdjunction (J X) Q).comp (restrictPushforwardAdjunction Q hf)

/-- Sheafification after ordinary presheaf restriction is naturally
the restriction of the original sheafification. -/
def openSheafificationIso :
    openPresheafRestriction hf ⋙ sheafify Y ≅ sheafify X ⋙ rationalOpenPullback hf :=
  (toRestrictedSheafAdjunction hf).leftAdjointUniq (restrictSheafAdjunction hf)

/-- The stalk on an open subspace is the stalk at the corresponding
point of the ambient space. -/
def rationalOpenPullbackStalkIso (F : RationalSheaves X) (y : Y) :
    (stalkFunctor Q (f y)).obj F.obj ≅
      (stalkFunctor Q y).obj ((rationalOpenPullback hf).obj F).obj :=
  stalkPullbackIso Q f F.obj y ≪≫
    (stalkFunctor Q y).mapIso
      (((pullbackPushforwardAdjunction Q f).leftAdjointUniq (openPresheafRestrictionAdjunction hf)).app F.obj)

/-- The open stalk comparison takes the germ of a section on the image
open to the germ of that same section on the smaller space. -/
theorem rationalOpenPullbackStalkIso_germ (F : RationalSheaves X) (U : Opens Y) (y : Y) (hy : y ∈ U) :
    germ F.obj (hf.functor.obj U) (f y) ⟨y,hy,rfl⟩ ≫ (rationalOpenPullbackStalkIso hf F y).hom =
      germ ((rationalOpenPullback hf).obj F).obj U y hy := by
  let A : X.Presheaf Q := F.obj
  let V := hf.functor.obj U
  let V' := (Opens.map f).obj V
  let a := pullbackPushforwardAdjunction Q f
  let b := openPresheafRestrictionAdjunction hf
  let k := (a.leftAdjointUniq b).hom.app A
  let r : U ⟶ V' := hf.isOpenMap.adjunction.unit.app U
  let z : hf.functor.obj V' ⟶ V := hf.isOpenMap.adjunction.counit.app V
  have hz : hf.functor.map r ≫ z = 𝟙 _ := hf.isOpenMap.adjunction.left_triangle_components U
  have hb : (a.unit.app A).app (op V) ≫ k.app (op V') = A.map z.op := by
    have h := Adjunction.unit_leftAdjointUniq_hom_app a b A
    have hh := NatTrans.congr_app h (op V)
    change (a.unit.app A).app (op V) ≫ k.app (op V') = (b.unit.app A).app (op V) at hh
    rw [hh]
    change (b.unit.app A).app (op V) = A.map z.op
    simp only [b, openPresheafRestrictionAdjunction, Adjunction.whiskerLeft_unit_app_app]
    rfl
  change germ A V (f y) _ ≫
    stalkPullbackHom Q f A y ≫ (stalkFunctor Q y).map k = germ ((openPresheafRestriction hf).obj A) U y hy
  rw [germ_stalkPullbackHom_assoc,stalkFunctor_map_germ,← Category.assoc,hb]
  let B : Y.Presheaf Q := (openPresheafRestriction hf).obj A
  have hr : B.map r.op ≫ germ B U y hy = germ B V' y (r.le hy) := germ_res B r y hy
  rw [← hr, ← Category.assoc]
  change A.map z.op ≫ A.map (hf.functor.map r).op ≫ germ B U y hy = _
  rw [← A.map_comp_assoc, ← op_comp, hz, op_id, A.map_id, Category.id_comp]

#print axioms openSheafificationIso
#print axioms rationalOpenPullbackStalkIso
#print axioms rationalOpenPullbackStalkIso_germ

end
end MumfordUpstream.RationalOpenSheafification
