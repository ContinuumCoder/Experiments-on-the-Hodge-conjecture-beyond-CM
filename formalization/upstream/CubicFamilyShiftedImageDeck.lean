import MumfordUpstream.CubicFamilyIntrinsicImageDeck
import MumfordUpstream.CubicIntrinsicShiftedImageDeck

/-! Degree-six ambient hypercohomology of the shifted moving Deligne image
has the intrinsic degree-four pullback after forgetting rational scalars. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.DerivedGlobalDeckShift MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.RationalAdditiveDeck
open MumfordUpstream.RationalDerivedGlobalScalarDeck MumfordUpstream.AdditiveGlobalDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

local instance (priority := 2000) familyShiftedImageDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev M := ModuleCat.{0} ℚ
private abbrev V : M ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance familyShiftedImageAsDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance familyShiftedImageQsDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance familyShiftedImageAmbientAdditiveDerived : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance familyShiftedImageAmbientRationalDerived : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance familyShiftedImageADerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance familyShiftedImageQDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance familyShiftedImageForgetAdditive : (rationalSheafForget X).Additive where map_add := by intros; rfl
local instance familyShiftedImageSectionsAdditive : Γ.Additive :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive (X := X)
local instance familyShiftedImagePAdditive : P.Additive where map_add := by intros; rfl

private abbrev R := P.rightDerivedFunctorPlus
private abbrev D (q : CubicPlaneParameter) := cubicFamilyClosedDeligneImage q
private abbrev A (q : CubicPlaneParameter) := (rationalSheafForget X).rightDerivedFunctorPlus.obj (D q)
private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev Q := derivedRationalGlobalSections X
private abbrev U := V.rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Hq := DerivedCategory.Plus.homologyFunctor M 4
private abbrev θ := additiveDerivedGlobalPushforwardIso E
private abbrev θq := derivedRationalGlobalSectionsPushforwardIso E
private abbrev β := rationalDerivedGlobalScalarIso X
private abbrev δq (q : CubicPlaneParameter) := (cubicFamilyClosedImageSheafDeckIso q).hom
private abbrev δ (q : CubicPlaneParameter) := forgetGeometricDeck E (δq q)

abbrev cubicFamilyShiftedAdditiveImage (q : CubicPlaneParameter) := (A q)⟦(-2 : ℤ)⟧

def cubicFamilyShiftedAdditiveDeck (q : CubicPlaneParameter) :
    cubicFamilyShiftedAdditiveImage q ⟶ R.obj (cubicFamilyShiftedAdditiveImage q) :=
  geometricPullbackShift R (δ q) (-2)

theorem cubicFamilyShiftedAdditiveDeck_isIso (q : CubicPlaneParameter) : IsIso (cubicFamilyShiftedAdditiveDeck q) := by
  have h : IsIso (δ q) := by
    change IsIso (forgetGeometricDeck E (δq q))
    unfold forgetGeometricDeck
    infer_instance
  let e := @asIso _ _ _ _ (δ q) h
  exact (((shiftFunctor _ (-2 : ℤ)).mapIso e) ≪≫ ((R.commShiftIso (-2 : ℤ)).app (A q)).symm).isIso_hom

private abbrev pull (q : CubicPlaneParameter) := G.map (δ q) ≫ θ.hom.app (A q)
private abbrev pullq (q : CubicPlaneParameter) := Q.map (δq q) ≫ θq.hom.app (D q)

def cubicFamilyShiftedAdditiveH6Deck (q : CubicPlaneParameter) :
    (H 6).obj (G.obj (cubicFamilyShiftedAdditiveImage q)) ⟶ (H 6).obj (G.obj (cubicFamilyShiftedAdditiveImage q)) :=
  (H 6).map (G.map (cubicFamilyShiftedAdditiveDeck q) ≫ θ.hom.app (cubicFamilyShiftedAdditiveImage q))

private def shiftComparison (q : CubicPlaneParameter) : (H 6).obj (G.obj (cubicFamilyShiftedAdditiveImage q)) ≅ (H 4).obj (G.obj (A q)) :=
  (H 6).mapIso ((G.commShiftIso (-2 : ℤ)).app (A q)) ≪≫
    (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).app (G.obj (A q)))

private theorem shiftComparison_deck (q : CubicPlaneParameter) :
    cubicFamilyShiftedAdditiveH6Deck q ≫ (shiftComparison q).hom = (shiftComparison q).hom ≫ (H 4).map (pull q) := by
  let v := ((G.commShiftIso (-2 : ℤ)).app (A q)).hom
  let s := ((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).hom
  let d := G.map (cubicFamilyShiftedAdditiveDeck q) ≫ θ.hom.app (cubicFamilyShiftedAdditiveImage q)
  let : NatTrans.CommShift θ.hom ℤ := additiveDerivedGlobalPushforwardIso_commShift E
  have h : d ≫ v = v ≫ (pull q)⟦(-2 : ℤ)⟧' := globalGeometricPullback_shift R G θ (δ q) (-2)
  have hn : (H 6).map ((pull q)⟦(-2 : ℤ)⟧') ≫ s.app (G.obj (A q)) =
      s.app (G.obj (A q)) ≫ (H 4).map (pull q) := s.naturality (pull q)
  change (H 6).map d ≫ (H 6).map v ≫ s.app (G.obj (A q)) = ((H 6).map v ≫ s.app (G.obj (A q))) ≫ (H 4).map (pull q)
  rw [← (H 6).map_comp_assoc, h, (H 6).map_comp_assoc, hn, Category.assoc]

private def scalarComparison (q : CubicPlaneParameter) : (H 4).obj (G.obj (A q)) ≅ V.obj (Hq.obj (Q.obj (D q))) :=
  (H 4).mapIso (β.app (D q)).symm ≪≫ (derivedExactCohomologyNatIso V 4).app (Q.obj (D q))

private theorem scalarComparison_deck (q : CubicPlaneParameter) :
    (H 4).map (pull q) ≫ (scalarComparison q).hom = (scalarComparison q).hom ≫ V.map (Hq.map (pullq q)) := by
  let b := β.app (D q)
  let t := (derivedExactCohomologyNatIso V 4).hom
  let h := H 4
  have hb : U.map (pullq q) ≫ b.hom = b.hom ≫ pull q := rationalDerivedGlobalScalarIso_geometricAction E (δq q)
  have hv : pull q ≫ b.inv = b.inv ≫ U.map (pullq q) := by
    apply (cancel_mono b.hom).mp
    calc
      _ = pull q := (Category.assoc _ _ _).trans ((congrArg (pull q ≫ ·) b.inv_hom_id).trans (Category.comp_id _))
      _ = b.inv ≫ b.hom ≫ pull q := (b.inv_hom_id_assoc _).symm
      _ = b.inv ≫ U.map (pullq q) ≫ b.hom := congrArg (b.inv ≫ ·) hb.symm
      _ = _ := (Category.assoc _ _ _).symm
  have ht : h.map (U.map (pullq q)) ≫ t.app (Q.obj (D q)) = t.app (Q.obj (D q)) ≫ V.map (Hq.map (pullq q)) :=
    t.naturality (pullq q)
  change h.map (pull q) ≫ h.map b.inv ≫ t.app (Q.obj (D q)) =
    (h.map b.inv ≫ t.app (Q.obj (D q))) ≫ V.map (Hq.map (pullq q))
  rw [← h.map_comp_assoc,hv,h.map_comp_assoc,ht,Category.assoc]

def cubicFamilyShiftedAdditiveH6Iso (q : CubicPlaneParameter) :
    (H 6).obj (G.obj (cubicFamilyShiftedAdditiveImage q)) ≅ V.obj (cubicFamilyIntersectionCohomology q 4) :=
  shiftComparison q ≪≫ scalarComparison q ≪≫ V.mapIso (cubicFamilyClosedImageIH4Iso q)

/-- The shifted ambient pullback agrees with the moving cubic's intrinsic
degree-four sign. -/
theorem cubicFamilyShiftedAdditiveH6Iso_deck (q : CubicPlaneParameter) (x : (H 6).obj (G.obj (cubicFamilyShiftedAdditiveImage q))) :
    (cubicFamilyShiftedAdditiveH6Iso q).hom (cubicFamilyShiftedAdditiveH6Deck q x) =
      cubicFamilyIH4Sign q ((cubicFamilyShiftedAdditiveH6Iso q).hom x) := by
  let h := (shiftComparison q).hom
  let e := (scalarComparison q).hom
  have f := ConcreteCategory.congr_hom (shiftComparison_deck q) x
  have g := ConcreteCategory.congr_hom (scalarComparison_deck q) (h x)
  have j := cubicFamilyClosedImageIH4Iso_inverse_deck q (e (h x))
  change (cubicFamilyClosedImageIH4Iso q).hom (e (h (cubicFamilyShiftedAdditiveH6Deck q x))) =
    cubicFamilyIH4Sign q ((cubicFamilyClosedImageIH4Iso q).hom (e (h x)))
  change h (cubicFamilyShiftedAdditiveH6Deck q x) = (H 4).map (pull q) (h x) at f
  change e ((H 4).map (pull q) (h x)) = Hq.map (pullq q) (e (h x)) at g
  rw [f,g]
  exact j

#print axioms cubicFamilyShiftedAdditiveH6Iso_deck

end

end MumfordUpstream.CubicAmbientTopology
