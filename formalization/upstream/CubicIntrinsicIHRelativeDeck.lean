import MumfordUpstream.CubicNormalizedIntrinsicDeck
import MumfordUpstream.CubicGeometricRelativeKernel

/-! # The intrinsic degree-four sign and the actual two-point relative germ kernel -/

namespace MumfordUpstream.CubicIntrinsicIHRelativeDeck

open CategoryTheory TopologicalSpace Set
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicNormalizedIntrinsicDeck MumfordUpstream.CubicGeometricRelativeKernel
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicGeometricSupportTruncation
open MumfordUpstream.CubicSupportDeligneComparison MumfordUpstream.CubicSingularRelativeKernel
open MumfordUpstream.CubicRelativePointSigns MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicGeometricSupportBetti
open MumfordUpstream.AdditiveGlobalDeck
open MumfordUpstream.AmbientBettiComparison
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000

private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev U : C ⥤ Ab := forget₂ _ _
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev A (Y : TopCat.{0}) := Y.Sheaf Ab
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance aDerived (Y : TopCat.{0}) : HasDerivedCategory (A Y) := HasDerivedCategory.standard _
local instance abDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance pAdditive : P.Additive where map_add := by intros; rfl

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev R := Γ.rightDerivedFunctorPlus
private abbrev S := (DerivedCategory.Plus.TStructure.t (C := A X)).truncLE 5 |>.obj compactCubicAdditiveSupportModel
private abbrev D := compactShiftedAdditiveImage
private abbrev hE : MapsTo E.hom (O : Set X) (O : Set X) :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev r := relativeSingularCohomologyMap Q E.hom hE 6
private abbrev θ := additiveDerivedGlobalPushforwardIso E
private abbrev σ := (compactGeometricSupportTruncationDeck 5).hom
private abbrev δ := compactShiftedAdditiveImageDeck

private def ambientImageIso : H.obj (R.obj S) ≅ H.obj (R.obj D) :=
  H.mapIso (R.mapIso compactNormalizedIntrinsicSupportIso)

private theorem ambientImageIso_deck : compactGeometricLowerSupportDeck ≫ ambientImageIso.hom =
    ambientImageIso.hom ≫ compactShiftedAdditiveImageH6Deck := by
  let a := compactNormalizedIntrinsicSupportIso.hom
  let G := P.rightDerivedFunctorPlus
  have h := compactNormalizedIntrinsicSupportIso_deck
  have hn : θ.hom.app S ≫ R.map a = R.map (G.map a) ≫ θ.hom.app D := (θ.hom.naturality a).symm
  have hG : (R.map σ ≫ θ.hom.app S) ≫ R.map a = R.map a ≫ (R.map δ ≫ θ.hom.app D) := by
    calc
      _ = R.map σ ≫ (θ.hom.app S ≫ R.map a) := Category.assoc _ _ _
      _ = R.map (σ ≫ G.map a) ≫ θ.hom.app D := by rw [hn, R.map_comp, Category.assoc]
      _ = _ := by rw [← h, R.map_comp, Category.assoc]
  exact (H.map_comp _ _).symm.trans ((congrArg H.map hG).trans (H.map_comp _ _))

private def supportToIH : H.obj (R.obj S) ≅ U.obj compactWitnessIH4 :=
  ambientImageIso ≪≫ compactShiftedAdditiveImageH6Iso

private theorem supportToIH_deck (x : H.obj (R.obj S)) :
    supportToIH.hom (compactGeometricLowerSupportDeck x) = compactWitnessSignIH4 (supportToIH.hom x) := by
  let a := ambientImageIso.hom
  let b := compactShiftedAdditiveImageH6Iso.hom
  have h := ConcreteCategory.congr_hom ambientImageIso_deck x
  change a (compactGeometricLowerSupportDeck x) = compactShiftedAdditiveImageH6Deck (a x) at h
  change b (a (compactGeometricLowerSupportDeck x)) = compactWitnessSignIH4 (b (a x))
  rw [h, compactShiftedAdditiveImageH6Iso_deck]

/-- Rational intersection cohomology with the intrinsic deck action is the
actual kernel of the two relative singular-cohomology germ maps. -/
def compactIntrinsicIH4RelativeGermKernelEquiv : compactWitnessIH4 ≃ₗ[ℚ] compactCubicRelativeGermKernel :=
  (rationalIsoOfAdditiveIso (supportToIH.symm ≪≫ compactGeometricLowerSupportKernelIso)).toLinearEquiv

/-- The rational comparison used in the relative pole argument is the
global cohomology map of the normalized intrinsic support morphism. -/
theorem compactIntrinsicIH4RelativeGermKernelEquiv_apply_val (x : compactWitnessIH4) :
    (compactIntrinsicIH4RelativeGermKernelEquiv x).val =
      (compactRelativeBettiToDerivedSupportIso 6).inv
        (H.map (R.map (compactNormalizedIntrinsicSupportIso.inv ≫
          (DerivedCategory.Plus.TStructure.t.truncLEι 5).app compactCubicAdditiveSupportModel))
          (compactShiftedAdditiveImageH6Iso.inv x)) := by
  let a := ambientImageIso
  let b := compactShiftedAdditiveImageH6Iso
  let i := (DerivedCategory.Plus.TStructure.t.truncLEι 5).app compactCubicAdditiveSupportModel
  let β := compactRelativeBettiToDerivedSupportIso 6
  change (compactGeometricLowerSupportKernelIso.hom (a.inv (b.inv x))).val = _
  rw [compactGeometricLowerSupportKernelIso_apply_val]
  have h : H.map (R.map (compactNormalizedIntrinsicSupportIso.inv ≫ i)) =
      a.inv ≫ H.map (R.map i) := by
    rw [R.map_comp, H.map_comp]
    rfl
  rw [h]
  rfl

/-- The intrinsic sign becomes the geometric pullback of relative Betti cohomology. -/
theorem compactIntrinsicIH4RelativeGermKernelEquiv_deck (x : compactWitnessIH4) :
    (compactIntrinsicIH4RelativeGermKernelEquiv (compactWitnessSignIH4 x)).val =
      r (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  let a := supportToIH
  let b := compactGeometricLowerSupportKernelIso.hom
  have h : a.inv (compactWitnessSignIH4 x) = compactGeometricLowerSupportDeck (a.inv x) := by
    apply (ConcreteCategory.bijective_of_isIso a.hom).injective
    rw [Iso.inv_hom_id_apply, supportToIH_deck, Iso.inv_hom_id_apply]
  change (b (a.inv (compactWitnessSignIH4 x))).val = r (b (a.inv x)).val
  rw [h]
  exact compactGeometricLowerSupportKernelIso_deck (a.inv x)

#print axioms compactIntrinsicIH4RelativeGermKernelEquiv_deck
#print axioms compactIntrinsicIH4RelativeGermKernelEquiv_apply_val

end

end MumfordUpstream.CubicIntrinsicIHRelativeDeck
