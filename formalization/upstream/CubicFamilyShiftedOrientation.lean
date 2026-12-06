import MumfordUpstream.CubicDeligneShiftedOrientation
import MumfordUpstream.CubicFamilyShiftedImageDeck
import MumfordUpstream.CubicFamilyRegularDeligneOrientation

/-! The orientation of the moving intrinsic image is its ambient constant
augmentation, shifted by the real codimension of the smooth hypersurface. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open Mumford.SingleDegreeNormalization
open MumfordUpstream.AdditiveConstantDeckFamily MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.CubicDeligneAdditiveOrientation MumfordUpstream.CubicDeligneShiftedOrientation
open MumfordUpstream.RationalAdditiveDeck MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedGlobalDeckShift
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

local instance (priority := 2000) familyShiftedOrientationDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS := X.Sheaf Ab
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev V := rationalSheafForget X
private abbrev Cst : Ab ⥤ AS := constantSheaf (Opens.grothendieckTopology X) Ab
private abbrev Q := rationalSheafPushforward E.hom
local instance familyShiftedOrientationAsD : HasDerivedCategory AS := HasDerivedCategory.standard _
local instance familyShiftedOrientationRsD : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance familyShiftedOrientationAbD : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance familyShiftedOrientationConstantAdditive : Cst.Additive :=
  inferInstanceAs ((constantSheaf (Opens.grothendieckTopology X) Ab).Additive)
local instance familyShiftedOrientationConstantLeft : Cst.IsLeftAdjoint :=
  (constantSheafAdj (Opens.grothendieckTopology X) Ab (isTerminalTop : IsTerminal (⊤ : Opens X))).isLeftAdjoint
local instance familyShiftedOrientationConstantLimits : PreservesFiniteLimits Cst :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const (Opens X)ᵒᵖ ⋙ presheafToSheaf (Opens.grothendieckTopology X) Ab))
local instance familyShiftedOrientationForgetAdditive : V.Additive where map_add := by intros; rfl
local instance familyShiftedOrientationForgetRight : V.IsRightAdjoint := rationalSheafForgetRightAdjoint X
local instance familyShiftedOrientationForgetLeft : V.IsLeftAdjoint := rationalSheafForgetLeftAdjoint X
local instance familyShiftedOrientationPAdd : P.Additive where map_add := by intros; rfl
local instance familyShiftedOrientationQAdd : Q.Additive where map_add := by intros; rfl
local instance familyShiftedOrientationPEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor

private abbrev ℚₐ := AddCommGrpCat.of ℚ
private abbrev K := (DerivedCategory.Plus.singleFunctor Ab 0).obj ℚₐ
private abbrev F := P.rightDerivedFunctorPlus
private abbrev S := shiftFunctor (DerivedCategory.Plus AS) (-2 : ℤ)
private abbrev H := DerivedCategory.Plus.homologyFunctor AS 2
private abbrev χ := (derivedExactCohomologyNatIso P 2).hom
private abbrev A (q : CubicPlaneParameter) := cubicFamilyClosedDeligneImage q
private abbrev B (q : CubicPlaneParameter) := V.rightDerivedFunctorPlus.obj (A q)
private abbrev α (q : CubicPlaneParameter) := V.rightDerivedFunctorPlus.map (cubicFamilyClosedImageAugmentation q)
private abbrev δ (q : CubicPlaneParameter) := forgetGeometricDeck E (cubicFamilyClosedImageSheafDeckIso q).hom
private abbrev β := (derivedAdditiveConstantDeckNatIso E).hom.app (K⟦(-2 : ℤ)⟧)

private theorem additiveAugmentation_deck (q : CubicPlaneParameter) :
    α q ≫ δ q = compactAdditiveImageConstantDeck ≫ F.map (α q) := by
  let U := V.rightDerivedFunctorPlus
  let W := Q.rightDerivedFunctorPlus
  let ξ := (rationalAdditiveDeckIso E).hom
  let a := cubicFamilyClosedImageAugmentation q
  let d := (cubicFamilyClosedImageSheafDeckIso q).hom
  let σ := (derivedRationalPushforwardConstantIso E).inv
  have hn : U.map (W.map a) ≫ ξ.app (A q) = ξ.app (constantRationalComplex X) ≫ F.map (U.map a) := ξ.naturality a
  change U.map a ≫ U.map d ≫ ξ.app (A q) = (U.map σ ≫ ξ.app (constantRationalComplex X)) ≫ F.map (U.map a)
  rw [← U.map_comp_assoc,cubicFamilyClosedImageAugmentation_deck,U.map_comp,Category.assoc,hn,Category.assoc]

private abbrev aug (q : CubicPlaneParameter) := constantShiftComparison.hom ≫ S.map (α q)

private theorem shiftedAugmentation_deck (q : CubicPlaneParameter) :
    aug q ≫ cubicFamilyShiftedAdditiveDeck q = β ≫ F.map (aug q) := by
  let t := constantShiftComparison.hom
  have h := shift_pullback_square (α q) compactAdditiveImageConstantDeck (δ q) (additiveAugmentation_deck q)
  change (t ≫ S.map (α q)) ≫ geometricPullbackShift F (δ q) (-2 : ℤ) = β ≫ F.map (t ≫ S.map (α q))
  rw [Category.assoc,h,← Category.assoc t,constantShiftComparison_deck,F.map_comp,Category.assoc]

def cubicFamilyShiftedDeligneOrientation (q : CubicPlaneParameter) : Cst.obj ℚₐ ⟶ H.obj (cubicFamilyShiftedAdditiveImage q) :=
  sourceCohomologyIso.inv ≫ H.map (aug q)

theorem cubicFamilyShiftedDeligneOrientation_deck (q : CubicPlaneParameter) :
    cubicFamilyShiftedDeligneOrientation q ≫ H.map (cubicFamilyShiftedAdditiveDeck q) ≫ χ.app (cubicFamilyShiftedAdditiveImage q) =
      constantRestriction E.hom ℚₐ ≫ P.map (cubicFamilyShiftedDeligneOrientation q) := by
  let L := cubicFamilyShiftedAdditiveImage q
  let u := sourceCohomologyIso
  let Y := (Cst.rightDerivedFunctorPlus).obj (K⟦(-2 : ℤ)⟧)
  let c := constantRestriction E.hom ℚₐ
  let qa := (derivedExactCohomologyNatIso Cst 2).hom.app (K⟦(-2 : ℤ)⟧)
  let qc := (additiveConstantDeckNatIso E).hom
  let w : (DerivedCategory.Plus.homologyFunctor Ab 2).obj (K⟦(-2 : ℤ)⟧) ≅ ℚₐ :=
    (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 2 0 (by decide)).app K) ≪≫
    (singleCohomologyIso Ab 0).app ℚₐ
  have hb : H.map β ≫ χ.app Y ≫ P.map qa = qa ≫ qc.app _ :=
    derivedAdditiveConstantDeckNatIso_cohomology E (K⟦(-2 : ℤ)⟧) 2
  have he : H.map β ≫ χ.app Y ≫ P.map u.hom = u.hom ≫ c := by
    change H.map β ≫ χ.app Y ≫ P.map (qa ≫ Cst.map w.hom) = (qa ≫ Cst.map w.hom) ≫ c
    have hn : qc.app _ ≫ P.map (Cst.map w.hom) = Cst.map w.hom ≫ c := (qc.naturality w.hom).symm
    rw [P.map_comp,← Category.assoc (χ.app Y),← Category.assoc,hb,Category.assoc,hn,Category.assoc]
  have hn : H.map (F.map (aug q)) ≫ χ.app L = χ.app Y ≫ P.map (H.map (aug q)) := χ.naturality (aug q)
  have ht : P.map u.hom ≫ P.map (u.inv ≫ H.map (aug q)) = P.map (H.map (aug q)) := by
    rw [← P.map_comp,u.hom_inv_id_assoc]
  have hf : H.map β ≫ χ.app Y ≫ P.map (H.map (aug q)) =
      u.hom ≫ c ≫ P.map (u.inv ≫ H.map (aug q)) := by
    calc
      _ = (H.map β ≫ χ.app Y ≫ P.map u.hom) ≫ P.map (u.inv ≫ H.map (aug q)) := by
        simp only [Category.assoc,ht]
      _ = _ := by rw [he,Category.assoc]
  change (u.inv ≫ H.map (aug q)) ≫ H.map (cubicFamilyShiftedAdditiveDeck q) ≫ χ.app L = c ≫ P.map (u.inv ≫ H.map (aug q))
  calc
    _ = u.inv ≫ H.map (aug q ≫ cubicFamilyShiftedAdditiveDeck q) ≫ χ.app L := by simp only [H.map_comp,Category.assoc]
    _ = u.inv ≫ H.map β ≫ (H.map (F.map (aug q)) ≫ χ.app L) := by rw [shiftedAugmentation_deck,H.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [hn,hf,u.inv_hom_id_assoc]

private abbrev hQ := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0
private abbrev hs := (DerivedCategory.Plus.homologyFunctor AS 0).shiftIso (-2 : ℤ) 2 0 (by decide)
private abbrev ξ := derivedExactCohomologyNatIso V 0

def cubicFamilyShiftedDeligneH2Iso (q : CubicPlaneParameter) :
    H.obj (cubicFamilyShiftedAdditiveImage q) ≅ V.obj (hQ.obj (A q)) := hs.app (B q) ≪≫ ξ.app (A q)

theorem cubicFamilyShiftedDeligneOrientation_compare (q : CubicPlaneParameter) :
    cubicFamilyShiftedDeligneOrientation q ≫ (cubicFamilyShiftedDeligneH2Iso q).hom =
      compactShiftedDeligneConstantScalarIso.hom ≫ V.map (cubicFamilyDeligneAugmentationH0 q) := by
  let p := cubicFamilyClosedImageAugmentation q
  let t := constantShiftComparison.hom
  let u := sourceCohomologyIso.inv
  let C := constantRationalComplex X
  let D := V.rightDerivedFunctorPlus.obj C
  let H₀ := DerivedCategory.Plus.homologyFunctor AS 0
  let w := (singleCohomologyIso (RationalSheaves X) 0).app (constantRationalSheaf X)
  have h₁ : H.map (S.map (α q)) ≫ hs.hom.app (B q) = hs.hom.app D ≫ H₀.map (α q) := hs.hom.naturality (α q)
  have h₂ : H₀.map (α q) ≫ ξ.hom.app (A q) = ξ.hom.app C ≫ V.map (hQ.map p) := ξ.hom.naturality p
  have h₃ : V.map w.hom ≫ V.map (cubicFamilyDeligneAugmentationH0 q) = V.map (hQ.map p) := by
    change V.map w.hom ≫ V.map (w.inv ≫ hQ.map p) = V.map (hQ.map p)
    rw [← V.map_comp,w.hom_inv_id_assoc]
  change (u ≫ H.map (t ≫ S.map (α q))) ≫ hs.hom.app (B q) ≫ ξ.hom.app (A q) =
    (u ≫ H.map t ≫ hs.hom.app D ≫ ξ.hom.app C ≫ V.map w.hom) ≫ V.map (cubicFamilyDeligneAugmentationH0 q)
  rw [H.map_comp]
  calc
    _ = u ≫ H.map t ≫ (H.map (S.map (α q)) ≫ hs.hom.app (B q)) ≫ ξ.hom.app (A q) := by simp only [Category.assoc]
    _ = u ≫ H.map t ≫ hs.hom.app D ≫ (H₀.map (α q) ≫ ξ.hom.app (A q)) := by rw [h₁]; simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc,h₃]

#print axioms cubicFamilyShiftedDeligneOrientation_deck
#print axioms cubicFamilyShiftedDeligneOrientation_compare

end

end MumfordUpstream.CubicAmbientTopology
