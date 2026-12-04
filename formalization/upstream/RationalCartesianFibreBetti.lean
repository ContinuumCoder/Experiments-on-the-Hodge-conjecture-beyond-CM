import MumfordUpstream.RationalHigherDirectImageCartesian
import MumfordUpstream.RationalBettiOpenFibre
import MumfordUpstream.CurveBettiStalkSheaf

/-! Ordinary fibre pullback under an actual Cartesian open restriction. -/

namespace MumfordUpstream.RationalHigherDirectImageCartesian

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.RationalBettiCartesianOpen
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S

local instance rationalDerivedCartesianFibreSheafify (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalCartesianFibreDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

private abbrev F (S : TopCat.{0}) := sheafToPresheaf (J S) R
private abbrev sh (S : TopCat.{0}) := presheafToSheaf (J S) R
private abbrev T {S : TopCat.{0}} (x : S) := stalkFunctor R x
private abbrev St {S : TopCat.{0}} (x : S) := F S ⋙ T x
private abbrev H (S : TopCat.{0}) (n : ℕ) := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)

variable {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
  (a : X' ⟶ X) {b : S' ⟶ S} (hb : IsOpenEmbedding b)
  (cf : a ≫ f = f' ≫ b)

variable (ha : IsEmbedding a) (hr : range a = f ⁻¹' range b)

section Derived

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace X'] [StronglyLocallyContractibleSpace X'] [MetrizableSpace X']
  (IX : InjectiveResolution (constantRationalSheaf X))
  (IX' : InjectiveResolution (constantRationalSheaf X'))

def higherDirectImageCartesianStalkIso (n : ℕ) (x : S') :
    directImageStalk f n (b x) ≅ directImageStalk f' n x :=
  rationalOpenPullbackStalkIso hb ((H S n).obj (directImageConstant f)) x ≪≫
    (St x).mapIso (higherDirectImageCartesianIso IX IX' a hb cf ha hr n)

/-- The native stalk restriction and the two ordinary fibre readouts
commute with pullback along the literal topological fibre map. -/
private theorem higherDirectImageCartesianStalkIso_fibre_of_model (n : ℕ) (x : S')
    (large : (T (b x)).map (toSheafify (J S) (fiberBettiPresheaf f n)) ≫
      (St (b x)).map (directImageBettiSheafIso f IX n).inv = (directImageBettiStalkIso f IX n (b x)).inv)
    (small : (T x).map (toSheafify (J S') (fiberBettiPresheaf f' n)) ≫
      (St x).map (directImageBettiSheafIso f' IX' n).inv = (directImageBettiStalkIso f' IX' n x).inv) :
    (higherDirectImageCartesianStalkIso a hb cf ha hr IX IX' n x).hom ≫
      derivedStalkToFiberBetti f' IX' n x =
    derivedStalkToFiberBetti f IX n (b x) ≫
      Functor.singularCohomologyPullback Q (cartesianFibreMap a cf x) n := by
  let e := higherDirectImageCartesianStalkIso a hb cf ha hr IX IX' n x
  let α := directImageBettiSheafIso f IX n
  let α' := directImageBettiSheafIso f' IX' n
  let β := directImageBettiStalkIso f IX n (b x)
  let β' := directImageBettiStalkIso f' IX' n x
  let P := fiberBettiPresheaf f n
  let P' := fiberBettiPresheaf f' n
  let t := rationalOpenPullbackStalkIso hb ((H S n).obj (directImageConstant f)) x
  let t' := rationalOpenPullbackStalkIso hb ((sh S).obj P) x
  let E := cartesianBettiSheafIso a hb cf ha hr n
  let u := toSheafify (J S) P
  let u' := toSheafify (J S') P'
  let L := rationalOpenPullback hb
  have h := rationalOpenPullbackStalkIso_naturality hb α.inv x
  change (St (b x)).map α.inv ≫ t.hom = t'.hom ≫ (St x).map (L.map α.inv) at h
  have hcancel : β.inv ≫ e.hom =
      (T (b x)).map u ≫ t'.hom ≫ (St x).map E.hom ≫ (St x).map α'.inv := by
    change β.inv ≫ t.hom ≫ (St x).map (L.map α.hom ≫ E.hom ≫ α'.inv) = _
    rw [← large, (St x).map_comp,
      (St x).map_comp]
    simp only [Category.assoc]
    change (T (b x)).map u ≫ (St (b x)).map α.inv ≫ t.hom ≫
      (St x).map (L.map α.hom) ≫ (St x).map E.hom ≫ (St x).map α'.inv = _
    let C := (St x).map E.hom ≫ (St x).map α'.inv
    have hk : (St x).map (L.map α.inv) ≫ (St x).map (L.map α.hom) = 𝟙 _ := by
      have hm : L.map α.inv ≫ L.map α.hom = 𝟙 _ :=
        (L.map_comp α.inv α.hom).symm.trans
          ((congrArg L.map α.inv_hom_id).trans (L.map_id _))
      exact ((St x).map_comp (L.map α.inv) (L.map α.hom)).symm.trans
        ((congrArg (St x).map hm).trans ((St x).map_id _))
    calc
      _ = (T (b x)).map u ≫ ((St (b x)).map α.inv ≫ t.hom) ≫
        (St x).map (L.map α.hom) ≫ C :=
        congrArg (fun z => (T (b x)).map u ≫ z) (Category.assoc _ _ _).symm
      _ = (T (b x)).map u ≫ (t'.hom ≫ (St x).map (L.map α.inv)) ≫
        (St x).map (L.map α.hom) ≫ C :=
        congrArg (fun z => (T (b x)).map u ≫ z ≫ (St x).map (L.map α.hom) ≫ C) h
      _ = (T (b x)).map u ≫ t'.hom ≫ ((St x).map (L.map α.inv) ≫
        (St x).map (L.map α.hom)) ≫ C := by simp only [Category.assoc]
      _ = _ := congrArg (fun z => (T (b x)).map u ≫ t'.hom ≫ z)
        ((congrArg (fun v => v ≫ C) hk).trans (Category.id_comp C))
  apply (cancel_epi β.inv).mp
  apply hom_ext_open_image_germs hb P x
  intro U hx
  let γ := P.germ (hb.functor.obj U) (b x) ⟨x,hx,rfl⟩
  let γ' := P'.germ U x hx
  let ρ := Functor.singularCohomologyPullback Q (cartesianOpenMap a hb cf U) n
  let π := Functor.singularCohomologyPullback Q (cartesianFibreMap a cf x) n
  let l := derivedStalkToFiberBetti f' IX' n x
  let r := derivedStalkToFiberBetti f IX n (b x)
  have hg : γ ≫ (T (b x)).map u ≫ t'.hom ≫ (St x).map E.hom =
    ρ ≫ γ' ≫ (T x).map u' := cartesianBettiSheaf_stalk_germ a hb cf ha hr n x U hx
  have hn : (T x).map u' ≫ (St x).map α'.inv = β'.inv := small
  have hl : γ' ≫ β'.inv ≫ l =
    Functor.singularCohomologyPullback Q (fiberToOpen f' x U hx) n :=
    derivedStalkToFiberBetti_germ f' IX' n x U hx
  have hrr : γ ≫ β.inv ≫ r =
    Functor.singularCohomologyPullback Q (fiberToOpen f (b x) (hb.functor.obj U) ⟨x,hx,rfl⟩) n :=
    derivedStalkToFiberBetti_germ f IX n (b x) (hb.functor.obj U) ⟨x,hx,rfl⟩
  change γ ≫ (β.inv ≫ e.hom ≫ l) = γ ≫ (β.inv ≫ r ≫ π)
  calc
    _ = γ ≫ (β.inv ≫ e.hom) ≫ l := by rw [Category.assoc]
    _ = (γ ≫ (T (b x)).map u ≫ t'.hom ≫ (St x).map E.hom) ≫ (St x).map α'.inv ≫ l := by
      rw [hcancel]
      simp only [Category.assoc]
    _ = ρ ≫ γ' ≫ ((T x).map u' ≫ (St x).map α'.inv) ≫ l := by
      rw [hg]
      simp only [Category.assoc]
    _ = ρ ≫ (γ' ≫ β'.inv ≫ l) := by rw [hn]
    _ = (γ ≫ β.inv ≫ r) ≫ π := by
      rw [hl,hrr]
      exact (Functor.singularCohomologyPullback_comp Q _ _ n).symm.trans
        ((congrArg (fun v => Functor.singularCohomologyPullback Q v n)
          (cartesianFibreMap_toOpen a hb cf x U hx).symm).trans
            (Functor.singularCohomologyPullback_comp Q _ _ n))
    _ = _ := by simp only [Category.assoc]

/-- Over a Cartesian open rectangle the derived direct-image stalk
comparison has the ordinary pullback on the two actual fibres. -/
theorem higherDirectImageCartesianStalkIso_fibre (n : ℕ) (x : S') :
    (higherDirectImageCartesianStalkIso a hb cf ha hr IX IX' n x).hom ≫
      derivedStalkToFiberBetti f' IX' n x =
    derivedStalkToFiberBetti f IX n (b x) ≫
      Functor.singularCohomologyPullback Q (cartesianFibreMap a cf x) n :=
  higherDirectImageCartesianStalkIso_fibre_of_model a hb cf ha hr IX IX' n x
    (directImageBettiStalk_of_sheafification f IX n (b x))
    (directImageBettiStalk_of_sheafification f' IX' n x)

#print axioms higherDirectImageCartesianStalkIso_fibre

end Derived
end
end MumfordUpstream.RationalHigherDirectImageCartesian

