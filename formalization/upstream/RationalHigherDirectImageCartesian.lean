import MumfordUpstream.RationalBettiCartesianOpen
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.ExactDerivedImageTransport

/-! Higher direct-image sheaves restrict along actual Cartesian open
rectangles, using the normalized Betti model. -/

namespace MumfordUpstream.RationalHigherDirectImageCartesian

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.RationalBettiCartesianOpen
open MumfordUpstream.ExactDerivedImageTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S
private abbrev sh (S : TopCat.{0}) := presheafToSheaf (J S) R
private abbrev C (S : TopCat.{0}) := RationalSheaves S

local instance rationalHigherCartesianSheafify (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance rationalHigherCartesianDerived (S : TopCat.{0}) : HasDerivedCategory (C S) :=
  HasDerivedCategory.standard _

private abbrev H (S : TopCat.{0}) (n : ℕ) := DerivedCategory.Plus.homologyFunctor (C S) (n : ℤ)

section OneFamily

variable {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace X'] [StronglyLocallyContractibleSpace X'] [MetrizableSpace X']
  (IX : InjectiveResolution (constantRationalSheaf X)) (IX' : InjectiveResolution (constantRationalSheaf X'))
  (a : X' ⟶ X) {b : S' ⟶ S} (hb : IsOpenEmbedding b)
  (cf : a ≫ f = f' ≫ b) (ha : IsEmbedding a) (hRange : range a = f ⁻¹' range b)

def higherDirectImageCartesianIso (n : ℕ) :
    (rationalOpenPullback hb).obj ((H S n).obj (directImageConstant f)) ≅
      (H S' n).obj (directImageConstant f') :=
  (rationalOpenPullback hb).mapIso (directImageBettiSheafIso f IX n) ≪≫
    cartesianBettiSheafIso a hb cf ha hRange n ≪≫ (directImageBettiSheafIso f' IX' n).symm

end OneFamily

section Pair

variable {X X' Z Z' S S' : TopCat.{0}}
  {f : X ⟶ S} {f' : X' ⟶ S'} {k : Z ⟶ S} {k' : Z' ⟶ S'}
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace X'] [StronglyLocallyContractibleSpace X'] [MetrizableSpace X']
  [LocallyPathConnectedSpace Z] [StronglyLocallyContractibleSpace Z] [MetrizableSpace Z]
  [LocallyPathConnectedSpace Z'] [StronglyLocallyContractibleSpace Z'] [MetrizableSpace Z']
  (IX : InjectiveResolution (constantRationalSheaf X)) (IX' : InjectiveResolution (constantRationalSheaf X'))
  (IZ : InjectiveResolution (constantRationalSheaf Z)) (IZ' : InjectiveResolution (constantRationalSheaf Z'))
  (a : X' ⟶ X) (z : Z' ⟶ Z) {b : S' ⟶ S}
  (i : Z ⟶ X) (i' : Z' ⟶ X') (hb : IsOpenEmbedding b)
  (cf : a ≫ f = f' ≫ b) (ck : z ≫ k = k' ≫ b)
  (h : i ≫ f = k) (h' : i' ≫ f' = k') (side : z ≫ i = i' ≫ a)
  (ha : IsEmbedding a) (ha' : IsEmbedding z)
  (hRange : range a = f ⁻¹' range b) (hRange' : range z = k ⁻¹' range b)

include side in
theorem higherDirectImageCartesianIso_naturality (n : ℕ)
    (v : directImageConstant f ⟶ directImageConstant k)
    (v' : directImageConstant f' ⟶ directImageConstant k')
    (nv : (H S n).map v ≫ (directImageBettiSheafIso k IZ n).hom =
      (directImageBettiSheafIso f IX n).hom ≫ (sh S).map (bettiFamilyMap i f k h n))
    (nv' : (H S' n).map v' ≫ (directImageBettiSheafIso k' IZ' n).hom =
      (directImageBettiSheafIso f' IX' n).hom ≫ (sh S').map (bettiFamilyMap i' f' k' h' n)) :
    (rationalOpenPullback hb).map ((H S n).map v) ≫
      (higherDirectImageCartesianIso IZ IZ' z hb ck ha' hRange' n).hom =
    (higherDirectImageCartesianIso IX IX' a hb cf ha hRange n).hom ≫ (H S' n).map v' := by
  let F := rationalOpenPullback hb
  let α := directImageBettiSheafIso f IX n
  let β := directImageBettiSheafIso k IZ n
  let α' := directImageBettiSheafIso f' IX' n
  let β' := directImageBettiSheafIso k' IZ' n
  let c₀ := (cartesianBettiSheafIso a hb cf ha hRange n).hom
  let c₁ := (cartesianBettiSheafIso z hb ck ha' hRange' n).hom
  let t := (sh S).map (bettiFamilyMap i f k h n)
  let t' := (sh S').map (bettiFamilyMap i' f' k' h' n)
  have hT : F.map t ≫ c₁ = c₀ ≫ t' :=
    cartesianBettiSheafIso_naturality a z i i' hb cf ck h h' side ha ha' hRange hRange' n
  have hR : t' ≫ β'.inv = α'.inv ≫ (H S' n).map v' := by
    apply (cancel_mono β'.hom).mp
    rw [Category.assoc,β'.inv_hom_id,Category.comp_id,Category.assoc,nv',α'.inv_hom_id_assoc]
  change F.map ((H S n).map v) ≫ (F.map β.hom ≫ c₁ ≫ β'.inv) =
    (F.map α.hom ≫ c₀ ≫ α'.inv) ≫ (H S' n).map v'
  rw [← F.map_comp_assoc,nv,F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hT,hR]

end Pair

section Image

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {U V : A} {U' V' : B} (s : U ⟶ U) (s' : U' ⟶ U') (r : U ⟶ V) (r' : U' ⟶ V')
  (e : F.obj U ≅ U') (u : F.obj V ≅ V')

omit [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
theorem oddImageRestriction_square (hs : F.map s ≫ e.hom = e.hom ≫ s')
    (hr : F.map r ≫ u.hom = e.hom ≫ r') :
    F.map ((𝟙 _ - s) ≫ r) ≫ u.hom = e.hom ≫ (𝟙 _ - s') ≫ r' := by
  calc
    _ = (𝟙 _ - F.map s) ≫ (e.hom ≫ r') := by
      rw [F.map_comp,Category.assoc,hr,F.map_sub,F.map_id]
    _ = (e.hom - e.hom ≫ s') ≫ r' := by
      rw [← Category.assoc,Preadditive.sub_comp,Category.id_comp,hs]
    _ = _ := by rw [← Category.assoc,Preadditive.comp_sub,Category.comp_id]

def oddImageRestrictionIso (hs : F.map s ≫ e.hom = e.hom ≫ s')
    (hr : F.map r ≫ u.hom = e.hom ≫ r') :
    F.obj (image ((𝟙 _ - s) ≫ r)) ≅ image ((𝟙 _ - s') ≫ r') :=
  exactImageIso F e u (oddImageRestriction_square F s s' r r' e u hs hr)

theorem oddImageRestrictionIso_factor (hs : F.map s ≫ e.hom = e.hom ≫ s')
    (hr : F.map r ≫ u.hom = e.hom ≫ r') :
    F.map (factorThruImage ((𝟙 _ - s) ≫ r)) ≫
      (oddImageRestrictionIso F s s' r r' e u hs hr).hom =
    e.hom ≫ factorThruImage ((𝟙 _ - s') ≫ r') :=
  exactImageIso_factor F e u _

end Image

#print axioms higherDirectImageCartesianIso_naturality
#print axioms oddImageRestrictionIso

end
end MumfordUpstream.RationalHigherDirectImageCartesian
