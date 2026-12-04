import MumfordUpstream.CubicDeligneConstantFamily
import MumfordUpstream.CubicIntrinsicShiftedImageDeck
import MumfordUpstream.CubicRegularAugmentationQuotient

/-! # The geometric ambient constant augmentation in the normal degree -/

namespace MumfordUpstream.CubicDeligneShiftedOrientation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open Mumford.SingleDegreeNormalization
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicDeligneAdditiveOrientation
open MumfordUpstream.CubicDeligneConstantFamily MumfordUpstream.CubicIntrinsicShiftedImageDeck
open MumfordUpstream.AdditiveConstantDeckFamily MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedGlobalDeckShift
open MumfordUpstream.CubicRegularAugmentationQuotient
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1120000

local instance (priority := 2000) standardDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS := X.Sheaf Ab
private abbrev RS := RationalSheaves X
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev V := rationalSheafForget X
private abbrev Cst : Ab ⥤ AS := constantSheaf (Opens.grothendieckTopology X) Ab
local instance asD : HasDerivedCategory AS := HasDerivedCategory.standard _
local instance rsD : HasDerivedCategory RS := HasDerivedCategory.standard _
local instance abD : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance cstAdd : Cst.Additive := inferInstanceAs ((constantSheaf (Opens.grothendieckTopology X) Ab).Additive)
local instance pAdd : P.Additive where map_add := by intros; rfl
local instance pEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor
local instance cstLeft : Cst.IsLeftAdjoint := (constantSheafAdj (Opens.grothendieckTopology X) Ab
  (isTerminalTop : IsTerminal (⊤ : Opens X))).isLeftAdjoint
local instance cstLimits : PreservesFiniteLimits Cst :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const (Opens X)ᵒᵖ ⋙ presheafToSheaf (Opens.grothendieckTopology X) Ab))

private abbrev q := AddCommGrpCat.of ℚ
private abbrev K := (DerivedCategory.Plus.singleFunctor Ab 0).obj q
private abbrev R := Cst.rightDerivedFunctorPlus
private abbrev F := P.rightDerivedFunctorPlus
private abbrev D := R.obj K
private abbrev B := V.rightDerivedFunctorPlus.obj (constantRationalComplex X)
private abbrev A := compactAdditiveClosedImage
private abbrev Θ := derivedAdditiveConstantDeckNatIso E
private abbrev s : ℤ := -2
private abbrev S := shiftFunctor (DerivedCategory.Plus AS) s
private abbrev H := DerivedCategory.Plus.homologyFunctor AS 2
private abbrev χ := (derivedExactCohomologyNatIso P 2).hom
private abbrev α := compactAdditiveImageAugmentation
private abbrev r := compactConstantFamilyComparison

theorem shift_pullback_square {U W : DerivedCategory.Plus AS}
    (p : U ⟶ W) (a : U ⟶ F.obj U) (b : W ⟶ F.obj W) (h : p ≫ b = a ≫ F.map p) :
    S.map p ≫ geometricPullbackShift F b s = geometricPullbackShift F a s ≫ F.map (S.map p) := by
  let σ := (F.commShiftIso s).inv
  have hn : S.map (F.map p) ≫ σ.app W = σ.app U ≫ F.map (S.map p) := σ.naturality p
  change S.map p ≫ S.map b ≫ σ.app W = (S.map a ≫ σ.app U) ≫ F.map (S.map p)
  rw [← S.map_comp_assoc, h, S.map_comp_assoc, hn, Category.assoc]

def constantShiftComparison : R.obj (K⟦s⟧) ≅ S.obj B :=
  ((R.commShiftIso s).app K) ≪≫ S.mapIso r.symm

private theorem familyDeckShift_normalized :
    Θ.hom.app (K⟦s⟧) ≫ F.map ((R.commShiftIso s).hom.app K) =
      (R.commShiftIso s).hom.app K ≫ geometricPullbackShift F (Θ.hom.app K) s := by
  let ρ := (R.commShiftIso s).hom.app K
  let σ := (F.commShiftIso s).app D
  let : NatTrans.CommShift Θ.hom ℤ := derivedAdditiveConstantDeckNatIso_commShift E
  have h : ρ ≫ S.map (Θ.hom.app K) = Θ.hom.app (K⟦s⟧) ≫ F.map ρ ≫ σ.hom := by
    simpa only [ρ, σ, Iso.app_hom, Functor.commShiftIso_comp_hom_app, Category.assoc] using
      NatTrans.shift_app_comm Θ.hom s K
  change Θ.hom.app (K⟦s⟧) ≫ F.map ρ = ρ ≫ S.map (Θ.hom.app K) ≫ σ.inv
  rw [← Category.assoc ρ, h]
  simp only [Category.assoc, σ.hom_inv_id]
  exact congrArg (Θ.hom.app (K⟦s⟧) ≫ ·) (Category.comp_id (F.map ρ)).symm

theorem constantShiftComparison_deck :
    constantShiftComparison.hom ≫ geometricPullbackShift F compactAdditiveImageConstantDeck s =
      Θ.hom.app (K⟦s⟧) ≫ F.map constantShiftComparison.hom := by
  let t := (R.commShiftIso s).hom.app K
  let a := compactAdditiveImageConstantDeck
  let b := Θ.hom.app K
  have h₀ : r.inv ≫ a = b ≫ F.map r.inv := by
    have h := compactConstantFamilyComparison_deck
    apply (cancel_epi r.hom).mp
    rw [r.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, ← F.map_comp, r.hom_inv_id, F.map_id, Category.comp_id]
  have h₁ := shift_pullback_square r.inv b a h₀
  change (t ≫ S.map r.inv) ≫ geometricPullbackShift F a s = Θ.hom.app (K⟦s⟧) ≫ F.map (t ≫ S.map r.inv)
  rw [Category.assoc, h₁, ← Category.assoc t, ← familyDeckShift_normalized, F.map_comp, Category.assoc]

/-- The ambient augmentation into the shifted closed Deligne image, using
the genuine constant coefficient system in degree two. -/
def compactShiftedDeligneAugmentation : R.obj (K⟦s⟧) ⟶ compactShiftedAdditiveImage :=
  constantShiftComparison.hom ≫ S.map α

/-- The augmentation in degree two commutes with the actual deck pullback. -/
theorem compactShiftedDeligneAugmentation_deck : compactShiftedDeligneAugmentation ≫ compactShiftedAdditiveImageDeck =
    Θ.hom.app (K⟦s⟧) ≫ F.map compactShiftedDeligneAugmentation := by
  let t := constantShiftComparison.hom
  let a := compactAdditiveImageConstantDeck
  let b := compactAdditiveClosedImageDeck
  have h₁ := shift_pullback_square α a b compactAdditiveImageAugmentation_deck
  change (t ≫ S.map α) ≫ geometricPullbackShift F b s = Θ.hom.app (K⟦s⟧) ≫ F.map (t ≫ S.map α)
  rw [Category.assoc, h₁, ← Category.assoc t, constantShiftComparison_deck, F.map_comp, Category.assoc]

private def coefficientIso2 : (DerivedCategory.Plus.homologyFunctor Ab 2).obj (K⟦s⟧) ≅ q :=
  (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso s 2 0 (by decide)).app K) ≪≫
    (singleCohomologyIso Ab 0).app q

def sourceCohomologyIso : H.obj (R.obj (K⟦s⟧)) ≅ Cst.obj q :=
  (derivedExactCohomologyNatIso Cst 2).app (K⟦s⟧) ≪≫ Cst.mapIso coefficientIso2

/-- The degree-two cohomology class of the genuine constant augmentation. -/
def compactShiftedDeligneOrientation : Cst.obj q ⟶ H.obj compactShiftedAdditiveImage :=
  sourceCohomologyIso.inv ≫ H.map compactShiftedDeligneAugmentation

/-- The positive normal line of the intrinsic image transforms by the actual
geometric constant pullback on the ambient space. -/
theorem compactShiftedDeligneOrientation_deck :
    compactShiftedDeligneOrientation ≫ H.map compactShiftedAdditiveImageDeck ≫ χ.app compactShiftedAdditiveImage =
      constantRestriction E.hom q ≫ P.map compactShiftedDeligneOrientation := by
  let Y := R.obj (K⟦s⟧)
  let a := compactShiftedDeligneAugmentation
  let b := Θ.hom.app (K⟦s⟧)
  let l := compactShiftedAdditiveImage
  let u := sourceCohomologyIso
  let d := compactShiftedAdditiveImageDeck
  let c := constantRestriction E.hom q
  let qa := (derivedExactCohomologyNatIso Cst 2).hom.app (K⟦s⟧)
  let qc := (additiveConstantDeckNatIso E).hom
  have hb : H.map b ≫ χ.app Y ≫ P.map qa = qa ≫ qc.app _ :=
    derivedAdditiveConstantDeckNatIso_cohomology E (K⟦s⟧) 2
  have he : H.map b ≫ χ.app Y ≫ P.map u.hom = u.hom ≫ c := by
    change H.map b ≫ χ.app Y ≫ P.map (qa ≫ Cst.map coefficientIso2.hom) =
      (qa ≫ Cst.map coefficientIso2.hom) ≫ c
    have hn : qc.app _ ≫ P.map (Cst.map coefficientIso2.hom) = Cst.map coefficientIso2.hom ≫ c :=
      (qc.naturality coefficientIso2.hom).symm
    rw [P.map_comp, ← Category.assoc (χ.app Y), ← Category.assoc, hb, Category.assoc, hn, Category.assoc]
  have hd : a ≫ d = b ≫ F.map a := compactShiftedDeligneAugmentation_deck
  have hn : H.map (F.map a) ≫ χ.app l = χ.app Y ≫ P.map (H.map a) := χ.naturality a
  have hf : H.map b ≫ χ.app Y ≫ P.map (H.map a) = u.hom ≫ c ≫ P.map (u.inv ≫ H.map a) := by
    calc
      _ = (H.map b ≫ χ.app Y ≫ P.map u.hom) ≫ P.map (u.inv ≫ H.map a) := by
        have ht : P.map u.hom ≫ P.map (u.inv ≫ H.map a) = P.map (H.map a) := by
          rw [← P.map_comp, u.hom_inv_id_assoc]
        simp only [Category.assoc, ht]
      _ = _ := by rw [he, Category.assoc]
  change (u.inv ≫ H.map a) ≫ H.map d ≫ χ.app l = c ≫ P.map (u.inv ≫ H.map a)
  calc
    _ = u.inv ≫ H.map (a ≫ d) ≫ χ.app l := by rw [H.map_comp]; simp only [Category.assoc]
    _ = u.inv ≫ H.map b ≫ (H.map (F.map a) ≫ χ.app l) := by rw [hd, H.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [hn, hf, u.inv_hom_id_assoc]

private abbrev QD := compactClosedDeligneImage
private abbrev QA := constantRationalComplex X
private abbrev hQ := DerivedCategory.Plus.homologyFunctor RS 0
private abbrev h0 := DerivedCategory.Plus.homologyFunctor AS 0
private abbrev hs := (DerivedCategory.Plus.homologyFunctor AS 0).shiftIso s 2 0 (by decide)
private abbrev ξ := derivedExactCohomologyNatIso V 0
private abbrev C₀ := constantRationalSheaf X
private abbrev w := (singleCohomologyIso RS 0).app C₀

/-- Degree two of the shifted closed image is the underlying additive
sheaf of degree zero of the actual rational closed Deligne image. -/
def compactShiftedDeligneH2Iso : H.obj compactShiftedAdditiveImage ≅ V.obj (hQ.obj QD) :=
  hs.app A ≪≫ ξ.app QD

/-- Both constant sources have the same underlying additive sheaf. -/
def compactShiftedDeligneConstantScalarIso : Cst.obj q ≅ V.obj C₀ :=
  sourceCohomologyIso.symm ≪≫ H.mapIso constantShiftComparison ≪≫ hs.app B ≪≫
    ξ.app QA ≪≫ V.mapIso w

/-- With the normal degree shift and scalar change made explicit, the
augmentation is the original intrinsic degree-zero constant map. -/
theorem compactShiftedDeligneOrientation_compare :
    compactShiftedDeligneOrientation ≫ compactShiftedDeligneH2Iso.hom =
      compactShiftedDeligneConstantScalarIso.hom ≫ V.map compactDeligneImageAugmentationH0 := by
  let p := compactClosedDeligneImageAugmentation
  let t := constantShiftComparison.hom
  let u := sourceCohomologyIso.inv
  have h₁ : H.map (S.map α) ≫ hs.hom.app A = hs.hom.app B ≫ h0.map α := hs.hom.naturality α
  have h₂ : h0.map α ≫ ξ.hom.app QD = ξ.hom.app QA ≫ V.map (hQ.map p) := ξ.hom.naturality p
  have h₃ : (V.mapIso w).hom ≫ V.map compactDeligneImageAugmentationH0 = V.map (hQ.map p) := by
    change V.map w.hom ≫ V.map (w.inv ≫ hQ.map p) = V.map (hQ.map p)
    rw [← V.map_comp, w.hom_inv_id_assoc]
  change (u ≫ H.map (t ≫ S.map α)) ≫ hs.hom.app A ≫ ξ.hom.app QD =
    (u ≫ H.map t ≫ hs.hom.app B ≫ ξ.hom.app QA ≫ (V.mapIso w).hom) ≫ V.map compactDeligneImageAugmentationH0
  rw [H.map_comp]
  calc
    _ = u ≫ H.map t ≫ (H.map (S.map α) ≫ hs.hom.app A) ≫ ξ.hom.app QD := by simp only [Category.assoc]
    _ = u ≫ H.map t ≫ hs.hom.app B ≫ (h0.map α ≫ ξ.hom.app QD) := by rw [h₁]; simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc, h₃]

#print axioms compactShiftedDeligneAugmentation_deck
#print axioms compactShiftedDeligneOrientation_deck
#print axioms compactShiftedDeligneOrientation_compare

end

end MumfordUpstream.CubicDeligneShiftedOrientation
