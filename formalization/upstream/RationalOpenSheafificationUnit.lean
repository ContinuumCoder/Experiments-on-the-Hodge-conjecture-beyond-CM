import MumfordUpstream.RationalOpenSheafification

/-! The open comparison respects the defining sheafification units. -/

namespace MumfordUpstream.RationalOpenSheafification

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.TopologicalSheafRestriction.IntrinsicCech

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.{0} ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X

local instance rationalOpenUnitSheafification (X : TopCat.{0}) : HasSheafify (J X) Q := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget Q) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable {X Y : TopCat.{0}} {f : Y ⟶ X} (hf : IsOpenEmbedding f)

theorem openSheafificationIso_unit (P : X.Presheaf Q) :
    toSheafify (J Y) ((openPresheafRestriction hf).obj P) ≫
        (sheafToPresheaf (J Y) Q).map ((openSheafificationIso hf).hom.app P) =
      (openPresheafRestriction hf).map (toSheafify (J X) P) := by
  let a := openPresheafRestrictionAdjunction hf
  let b := sheafificationAdjunction (J Y) Q
  let c := sheafificationAdjunction (J X) Q
  let d := restrictPushforwardAdjunction Q hf
  let e := (openSheafificationIso hf).hom.app P
  let A := openPresheafRestriction hf
  let B := TopCat.Presheaf.pushforward Q f
  let u := toSheafify (J X) P
  have h := Adjunction.unit_leftAdjointUniq_hom_app (a.comp b) (c.comp d) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  have hd :
      (sheafToPresheaf (J X) Q).map (d.unit.app ((presheafToSheaf (J X) Q).obj P)) =
        a.unit.app ((presheafToSheaf (J X) Q).obj P).obj := by
    apply NatTrans.ext
    funext V
    let := hf.functor_isContinuous
    exact Adjunction.sheafPushforwardContinuous_unit_app_hom_app
      hf.isOpenMap.adjunction (J Y) (J X) _ V
  change a.unit.app P ≫ B.map (toSheafify (J Y) (A.obj P)) ≫
      B.map ((sheafToPresheaf (J Y) Q).map e) =
    u ≫ (sheafToPresheaf (J X) Q).map (d.unit.app ((presheafToSheaf (J X) Q).obj P)) at h
  have hu : a.unit.app P ≫ B.map (A.map u) = u ≫
      a.unit.app ((presheafToSheaf (J X) Q).obj P).obj := (a.unit.naturality u).symm
  rw [hd, ← hu, ← B.map_comp] at h
  apply (a.homEquiv _ _).injective
  simpa only [Adjunction.homEquiv_unit] using h

/-- Germs on the image opens of an open embedding determine any map out
of the original stalk at that point. -/
theorem hom_ext_open_image_germs (P : X.Presheaf Q) (y : Y) {A : Q}
    {u v : P.stalk (f y) ⟶ A}
    (h : ∀ (U : Opens Y) (hy : y ∈ U),
      P.germ (hf.functor.obj U) (f y) ⟨y,hy,rfl⟩ ≫ u =
        P.germ (hf.functor.obj U) (f y) ⟨y,hy,rfl⟩ ≫ v) : u = v := by
  apply colimit.hom_ext
  intro N
  let V := N.unop.1
  let V' := (Opens.map f).obj V
  let m : hf.functor.obj V' ⟶ V := hf.isOpenMap.adjunction.counit.app V
  have hy : y ∈ V' := N.unop.2
  change P.germ V (f y) N.unop.2 ≫ u = P.germ V (f y) N.unop.2 ≫ v
  rw [← P.germ_res m (f y) ⟨y,hy,rfl⟩, Category.assoc, Category.assoc, h V' hy]

theorem rationalOpenPullbackStalkIso_naturality {F G : RationalSheaves X} (m : F ⟶ G) (y : Y) :
    (stalkFunctor Q (f y)).map ((sheafToPresheaf (J X) Q).map m) ≫
      (rationalOpenPullbackStalkIso hf G y).hom =
    (rationalOpenPullbackStalkIso hf F y).hom ≫ (stalkFunctor Q y).map
      ((sheafToPresheaf (J Y) Q).map ((rationalOpenPullback hf).map m)) := by
  apply hom_ext_open_image_germs hf F.obj y
  intro U hy
  rw [stalkFunctor_map_germ_assoc]
  let V := hf.functor.obj U
  let F' := (rationalOpenPullback hf).obj F
  let G' := (rationalOpenPullback hf).obj G
  let T := stalkFunctor Q y
  change m.hom.app (op V) ≫
      germ G.obj V (f y) _ ≫ (rationalOpenPullbackStalkIso hf G y).hom =
    germ F.obj V (f y) _ ≫ (rationalOpenPullbackStalkIso hf F y).hom ≫
      T.map ((rationalOpenPullback hf).map m).hom
  rw [rationalOpenPullbackStalkIso_germ hf G U y hy,
    reassoc_of% (rationalOpenPullbackStalkIso_germ hf F U y hy)]
  change m.hom.app (op V) ≫ germ G'.obj U y hy =
    germ F'.obj U y hy ≫ T.map ((rationalOpenPullback hf).map m).hom
  rw [stalkFunctor_map_germ]
  rfl

#print axioms openSheafificationIso_unit
#print axioms rationalOpenPullbackStalkIso_naturality

end
end MumfordUpstream.RationalOpenSheafification
