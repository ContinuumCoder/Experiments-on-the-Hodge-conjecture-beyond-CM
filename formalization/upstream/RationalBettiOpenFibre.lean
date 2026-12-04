import MumfordUpstream.RationalBettiCartesianOpen
import MumfordUpstream.RationalOpenSheafificationUnit

/-! Ordinary fibre pullback under an actual Cartesian open restriction. -/

namespace MumfordUpstream.RationalHigherDirectImageCartesian

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.RationalBettiCartesianOpen
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S

local instance rationalCartesianFibreSheafify (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev F (S : TopCat.{0}) := sheafToPresheaf (J S) R
private abbrev sh (S : TopCat.{0}) := presheafToSheaf (J S) R
private abbrev T {S : TopCat.{0}} (x : S) := stalkFunctor R x
private abbrev St {S : TopCat.{0}} (x : S) := F S ⋙ T x

variable {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
  (a : X' ⟶ X) {b : S' ⟶ S} (hb : IsOpenEmbedding b)
  (cf : a ≫ f = f' ≫ b)

/-- The actual map of topological fibres induced by the open rectangle. -/
def cartesianFibreMap (x : S') : fiberSpace f' x ⟶ fiberSpace f (b x) :=
  TopCat.ofHom ⟨fun z => ⟨a z.val, (ConcreteCategory.congr_hom cf z.val).trans
    (congrArg b.hom z.property)⟩, (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem cartesianFibreMap_toOpen (x : S') (U : Opens S') (hx : x ∈ U) :
    cartesianFibreMap a cf x ≫ fiberToOpen f (b x) (hb.functor.obj U) ⟨x,hx,rfl⟩ =
      fiberToOpen f' x U hx ≫ cartesianOpenMap a hb cf U := by
  ext z
  rfl

variable (ha : IsEmbedding a) (hr : range a = f ⁻¹' range b)

private theorem cartesianBettiSheafIso_unit (n : ℕ) :
    (openPresheafRestriction hb).map (toSheafify (J S) (fiberBettiPresheaf f n)) ≫
      (F S').map (cartesianBettiSheafIso a hb cf ha hr n).hom =
    (cartesianBettiPresheafIso a hb cf ha hr n).hom ≫ toSheafify (J S') (fiberBettiPresheaf f' n) := by
  let P := fiberBettiPresheaf f n
  let e := cartesianBettiPresheafIso a hb cf ha hr n
  let t := (openSheafificationIso hb).app P
  change (openPresheafRestriction hb).map (toSheafify (J S) P) ≫
      (F S').map (t.inv ≫ (sh S').map e.hom) = _
  rw [← openSheafificationIso_unit hb P, (F S').map_comp]
  simp only [Category.assoc, ← (F S').map_comp_assoc]
  have ht : (openSheafificationIso hb).hom.app P ≫ t.inv = 𝟙 _ := t.hom_inv_id
  have hh : (F S').map ((openSheafificationIso hb).hom.app P ≫ t.inv) = 𝟙 _ :=
    (congrArg (F S').map ht).trans ((F S').map_id _)
  rw [hh]
  exact (congrArg (fun z => toSheafify (J S') ((openPresheafRestriction hb).obj P) ≫ z)
    (Category.id_comp ((F S').map ((sh S').map e.hom)))).trans
      (toSheafify_naturality (J S') e.hom).symm

theorem cartesianBettiSheaf_stalk_germ (n : ℕ) (x : S') (U : Opens S') (hx : x ∈ U) :
    (fiberBettiPresheaf f n).germ (hb.functor.obj U) (b x) ⟨x,hx,rfl⟩ ≫
      (T (b x)).map (toSheafify (J S) (fiberBettiPresheaf f n)) ≫
      (rationalOpenPullbackStalkIso hb ((sh S).obj (fiberBettiPresheaf f n)) x).hom ≫
      (St x).map (cartesianBettiSheafIso a hb cf ha hr n).hom =
    Functor.singularCohomologyPullback Q (cartesianOpenMap a hb cf U) n ≫
      (fiberBettiPresheaf f' n).germ U x hx ≫
      (T x).map (toSheafify (J S') (fiberBettiPresheaf f' n)) := by
  let P := fiberBettiPresheaf f n
  let P' := fiberBettiPresheaf f' n
  let E := cartesianBettiSheafIso a hb cf ha hr n
  let A := openPresheafRestriction hb
  let V := hb.functor.obj U
  let u := toSheafify (J S) P
  let u' := toSheafify (J S') P'
  let r := (cartesianBettiPresheafIso a hb cf ha hr n).hom
  let t := (rationalOpenPullbackStalkIso hb ((sh S).obj P) x).hom
  have hg := rationalOpenPullbackStalkIso_germ hb ((sh S).obj P) U x hx
  change germ ((sh S).obj P).obj V (b x) _ ≫ t =
    germ (A.obj ((sh S).obj P).obj) U x hx at hg
  change P.germ V (b x) _ ≫ (T (b x)).map u ≫ t ≫ (T x).map ((F S').map E.hom) =
    r.app (op U) ≫ P'.germ U x hx ≫ (T x).map u'
  rw [stalkFunctor_map_germ_assoc, reassoc_of% hg, stalkFunctor_map_germ]
  have hunit := NatTrans.congr_app (cartesianBettiSheafIso_unit a hb cf ha hr n) (op U)
  change u.app (op V) ≫ ((F S').map E.hom).app (op U) =
    r.app (op U) ≫ u'.app (op U) at hunit
  rw [← Category.assoc, hunit, Category.assoc]
  exact congrArg (fun z => r.app (op U) ≫ z) (stalkFunctor_map_germ U x hx u').symm

#print axioms cartesianBettiSheaf_stalk_germ

end
end MumfordUpstream.RationalHigherDirectImageCartesian

