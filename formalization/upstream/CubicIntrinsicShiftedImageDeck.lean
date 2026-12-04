import MumfordUpstream.CubicDeligneAdditiveOrientation
import MumfordUpstream.DerivedGlobalDeckShift
import MumfordUpstream.RationalDerivedGlobalScalarDeck

/-! # Shifted ambient global sections and the intrinsic cubic deck action -/

namespace MumfordUpstream.CubicIntrinsicShiftedImageDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicDeligneAdditiveOrientation MumfordUpstream.CubicIntrinsicImageDeck
open MumfordUpstream.DerivedDeligneImageAugmentation
open MumfordUpstream.DerivedGlobalDeckShift MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.RationalDerivedGlobalScalarDeck MumfordUpstream.AdditiveGlobalDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local instance (priority := 2000) standardDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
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
local instance asDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance qsDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance aDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance qDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance pAdditive : P.Additive where map_add := by intros; rfl

private abbrev R := P.rightDerivedFunctorPlus
private abbrev A := compactAdditiveClosedImage
private abbrev D := compactClosedDeligneImage
private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev Q := derivedRationalGlobalSections X
private abbrev U := V.rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Hq := DerivedCategory.Plus.homologyFunctor M 4
private abbrev θ := additiveDerivedGlobalPushforwardIso E
private abbrev θq := derivedRationalGlobalSectionsPushforwardIso E
private abbrev β := rationalDerivedGlobalScalarIso X
private abbrev δ := compactAdditiveClosedImageDeck
private abbrev δq := compactClosedDeligneImageDeck

/-- The shifted actual additive closed image puts the normal cohomology in degree two. -/
abbrev compactShiftedAdditiveImage := A⟦(-2 : ℤ)⟧

/-- The intrinsic geometric pullback of the actual closed image in the normal degree. -/
def compactShiftedAdditiveImageDeck : compactShiftedAdditiveImage ⟶ R.obj compactShiftedAdditiveImage :=
  geometricPullbackShift R δ (-2)

theorem compactShiftedAdditiveImageDeck_isIso : IsIso compactShiftedAdditiveImageDeck := by
  let d := @asIso _ _ _ _ δ compactAdditiveClosedImageDeck_isIso
  let p := (shiftFunctor _ (-2 : ℤ)).mapIso d
  let q := ((R.commShiftIso (-2 : ℤ)).app A).symm
  exact (p ≪≫ q).isIso_hom

private abbrev pull := G.map δ ≫ θ.hom.app A
private abbrev pullq := Q.map δq ≫ θq.hom.app D

/-- The actual pullback on hypercohomology of the shifted closed Deligne image. -/
def compactShiftedAdditiveImageH6Deck : (H 6).obj (G.obj compactShiftedAdditiveImage) ⟶
    (H 6).obj (G.obj compactShiftedAdditiveImage) :=
  (H 6).map (G.map compactShiftedAdditiveImageDeck ≫ θ.hom.app compactShiftedAdditiveImage)

private def shiftComparison : (H 6).obj (G.obj compactShiftedAdditiveImage) ≅ (H 4).obj (G.obj A) :=
  (H 6).mapIso ((G.commShiftIso (-2 : ℤ)).app A) ≪≫
    (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).app (G.obj A))

private theorem shiftComparison_deck :
    compactShiftedAdditiveImageH6Deck ≫ shiftComparison.hom = shiftComparison.hom ≫ (H 4).map pull := by
  let v := ((G.commShiftIso (-2 : ℤ)).app A).hom
  let s := ((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 6 4 (by norm_num)).hom
  let d := G.map compactShiftedAdditiveImageDeck ≫ θ.hom.app compactShiftedAdditiveImage
  let : NatTrans.CommShift θ.hom ℤ := additiveDerivedGlobalPushforwardIso_commShift E
  have h : d ≫ v = v ≫ pull⟦(-2 : ℤ)⟧' := globalGeometricPullback_shift R G θ δ (-2)
  have hn : (H 6).map (pull⟦(-2 : ℤ)⟧') ≫ s.app (G.obj A) = s.app (G.obj A) ≫ (H 4).map pull := s.naturality pull
  change (H 6).map d ≫ (H 6).map v ≫ s.app (G.obj A) = ((H 6).map v ≫ s.app (G.obj A)) ≫ (H 4).map pull
  rw [← (H 6).map_comp_assoc, h, (H 6).map_comp_assoc, hn, Category.assoc]

private def scalarComparison : (H 4).obj (G.obj A) ≅ V.obj (Hq.obj (Q.obj D)) :=
  (H 4).mapIso (β.app D).symm ≪≫ (derivedExactCohomologyNatIso V 4).app (Q.obj D)

private theorem scalarComparison_deck :
    (H 4).map pull ≫ scalarComparison.hom = scalarComparison.hom ≫ V.map (Hq.map pullq) := by
  let b := β.app D
  let t := (derivedExactCohomologyNatIso V 4).hom
  let h := H 4
  have hb : U.map pullq ≫ b.hom = b.hom ≫ pull := rationalDerivedGlobalScalarIso_geometricAction E δq
  have hv : pull ≫ b.inv = b.inv ≫ U.map pullq := by
    apply (cancel_mono b.hom).mp
    calc
      _ = pull := (Category.assoc _ _ _).trans ((congrArg (pull ≫ ·) b.inv_hom_id).trans (Category.comp_id pull))
      _ = b.inv ≫ b.hom ≫ pull := (b.inv_hom_id_assoc pull).symm
      _ = b.inv ≫ U.map pullq ≫ b.hom := congrArg (b.inv ≫ ·) hb.symm
      _ = _ := (Category.assoc _ _ _).symm
  have ht : h.map (U.map pullq) ≫ t.app (Q.obj D) = t.app (Q.obj D) ≫ V.map (Hq.map pullq) := t.naturality pullq
  change h.map pull ≫ h.map b.inv ≫ t.app (Q.obj D) = (h.map b.inv ≫ t.app (Q.obj D)) ≫ V.map (Hq.map pullq)
  rw [← h.map_comp_assoc, hv, h.map_comp_assoc, ht, Category.assoc]

private theorem nativePullback (x : Hq.obj (Q.obj D)) :
    compactClosedImageIH4Iso.hom (Hq.map pullq x) = compactWitnessSignIH4 (compactClosedImageIH4Iso.hom x) := by
  let a := θq.app D
  let sr : TopCat.of compactWitnessRegularOpen ≅ TopCat.of compactWitnessRegularOpen :=
    TopCat.isoOfHomeo compactWitnessRegularInvolution
  let b := (deligneImageHomeomorphismIso
      compactWitnessRegularInclusion compactWitnessRegularInclusion_isOpenEmbedding
      (TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩) 4
      sr (TopCat.isoOfHomeo compactWitnessInvolution) E
      compactWitnessRegularInclusion_equivariant.symm
      (by apply TopCat.hom_ext; apply ContinuousMap.ext; exact fun y => (witnessInclusion_equivariant y).symm))
  have h : pullq ≫ a.inv ≫ Q.map b.hom = 𝟙 _ := by
    change (Q.map b.inv ≫ a.hom) ≫ a.inv ≫ Q.map b.hom = 𝟙 _
    simp only [Category.assoc, a.hom_inv_id_assoc, ← Q.map_comp, b.inv_hom_id, Q.map_id]
  have hy : compactClosedImageIH4Deck (Hq.map pullq x) = x := by
    have h₁ : Hq.map pullq ≫ Hq.map (a.inv ≫ Q.map b.hom) = 𝟙 _ := by
      rw [← Hq.map_comp, h, Hq.map_id]
    exact ConcreteCategory.congr_hom h₁ x
  have hz := compactClosedImageIH4Iso_deck (Hq.map pullq x)
  rw [hy] at hz
  exact (compactWitnessSignIH4_involutive _).symm.trans (congrArg compactWitnessSignIH4 hz.symm)

/-- The ambient shifted cohomology of the actual additive closed Deligne
image is the intrinsic rational intersection cohomology with forgotten scalars. -/
def compactShiftedAdditiveImageH6Iso : (H 6).obj (G.obj compactShiftedAdditiveImage) ≅ V.obj compactWitnessIH4 :=
  shiftComparison ≪≫ scalarComparison ≪≫ V.mapIso compactClosedImageIH4Iso

/-- The actual shifted ambient deck pullback agrees with the intrinsic degree-four sign map. -/
theorem compactShiftedAdditiveImageH6Iso_deck (x : (H 6).obj (G.obj compactShiftedAdditiveImage)) :
    compactShiftedAdditiveImageH6Iso.hom (compactShiftedAdditiveImageH6Deck x) =
      compactWitnessSignIH4 (compactShiftedAdditiveImageH6Iso.hom x) := by
  let h := shiftComparison.hom
  let q := scalarComparison.hom
  have f := ConcreteCategory.congr_hom shiftComparison_deck x
  have g := ConcreteCategory.congr_hom scalarComparison_deck (h x)
  have j := nativePullback (q (h x))
  change compactClosedImageIH4Iso.hom (q (h (compactShiftedAdditiveImageH6Deck x))) =
    compactWitnessSignIH4 (compactClosedImageIH4Iso.hom (q (h x)))
  change h (compactShiftedAdditiveImageH6Deck x) = (H 4).map pull (h x) at f
  change q ((H 4).map pull (h x)) = Hq.map pullq (q (h x)) at g
  rw [f, g, j]

#print axioms compactShiftedAdditiveImageH6Iso_deck

end

end MumfordUpstream.CubicIntrinsicShiftedImageDeck
