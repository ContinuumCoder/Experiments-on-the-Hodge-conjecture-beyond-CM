import MumfordUpstream.CubicIntrinsicImageDeck
import MumfordUpstream.RationalAdditiveDeck
import MumfordUpstream.RationalDeligneImageCohomologyDeck

/-! # The additive constant augmentation of the actual closed Deligne image -/

namespace MumfordUpstream.CubicDeligneAdditiveOrientation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.DerivedDeligneImageAugmentation MumfordUpstream.RationalAdditiveDeck
open MumfordUpstream.RationalDeligneImageCohomologyDeck MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
local instance asDerived (X : TopCat.{0}) : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance qDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev X := ambientTop
private abbrev Z := compactWitnessTop
private abbrev j := compactWitnessRegularInclusion
private abbrev hj := compactWitnessRegularInclusion_isOpenEmbedding
private abbrev f : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev S : Z ≅ Z := TopCat.isoOfHomeo compactWitnessInvolution
private abbrev S₀ : TopCat.of compactWitnessRegularOpen ≅ TopCat.of compactWitnessRegularOpen :=
  TopCat.isoOfHomeo compactWitnessRegularInvolution
private abbrev hS : j ≫ S.hom = S₀.hom ≫ j := compactWitnessRegularInclusion_equivariant.symm
private theorem hE : f ≫ E.hom = S.hom ≫ f := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact fun x => (witnessInclusion_equivariant x).symm

private abbrev V := rationalSheafForget X
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev F := rationalSheafPushforward E.hom
local instance paAdditive : P.Additive where map_add := by intros; rfl
local instance pqAdditive : F.Additive where map_add := by intros; rfl
local instance pqEquiv : F.IsEquivalence := (rationalSheafPushforwardEquivalence E).isEquivalence_functor
local instance paEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor

private abbrev M := constantRationalComplex X
private abbrev D := (derivedRationalPushforward f).obj compactWitnessDeligneComplex
private abbrev a := deligneImageConstantAugmentation j hj f 4 (by decide)
private abbrev σ := (derivedRationalPushforwardConstantIso E).inv
private abbrev δ := (deligneImageHomeomorphismIso j hj f 4 S₀ S E hS hE).inv
private abbrev U := V.rightDerivedFunctorPlus
private abbrev T := P.rightDerivedFunctorPlus
private abbrev W := F.rightDerivedFunctorPlus

/-- The actual rational Deligne complex pushed along the compact closed inclusion. -/
abbrev compactClosedDeligneImage := D

/-- The genuine constant augmentation of the rational closed Deligne image. -/
abbrev compactClosedDeligneImageAugmentation : M ⟶ D := a

/-- Pullback along the two fixed compact deck homeomorphisms. -/
def compactClosedDeligneImageDeck : D ⟶ W.obj D := δ

/-- The intrinsic closed Deligne image with its underlying additive coefficients. -/
abbrev compactAdditiveClosedImage := U.obj D

/-- The topological deck morphism of the additive closed image of the intrinsic complex. -/
def compactAdditiveClosedImageDeck : compactAdditiveClosedImage ⟶ T.obj compactAdditiveClosedImage :=
  forgetGeometricDeck E compactClosedDeligneImageDeck

theorem compactAdditiveClosedImageDeck_isIso : IsIso compactAdditiveClosedImageDeck := by
  unfold compactAdditiveClosedImageDeck forgetGeometricDeck compactClosedDeligneImageDeck
  infer_instance

/-- The coefficient pullback on the ambient constant complex after exact scalar restriction. -/
def compactAdditiveImageConstantDeck : U.obj M ⟶ T.obj (U.obj M) := forgetGeometricDeck E σ

/-- The intrinsic closed-image augmentation by the actual ambient constant complex. -/
def compactAdditiveImageAugmentation : U.obj M ⟶ compactAdditiveClosedImage := U.map a

/-- The intrinsic closed-image augmentation intertwines the two actual geometric deck maps. -/
theorem compactAdditiveImageAugmentation_deck :
    compactAdditiveImageAugmentation ≫ compactAdditiveClosedImageDeck =
      compactAdditiveImageConstantDeck ≫ T.map compactAdditiveImageAugmentation := by
  let t := deligneImageHomeomorphismIso j hj f 4 S₀ S E hS hE
  let ξ := (rationalAdditiveDeckIso E).hom
  have h : σ ≫ W.map a ≫ t.hom = a := deligneImageConstantAugmentation_deck j hj f 4 S₀ S E hS hE (by decide)
  have hv : a ≫ δ = σ ≫ W.map a := (Iso.comp_inv_eq t).mpr (h.symm.trans (Category.assoc _ _ _).symm)
  have hn : U.map (W.map a) ≫ ξ.app D = ξ.app M ≫ T.map (U.map a) := ξ.naturality a
  change U.map a ≫ U.map δ ≫ ξ.app D = (U.map σ ≫ ξ.app M) ≫ T.map (U.map a)
  rw [← U.map_comp_assoc, hv, U.map_comp, Category.assoc, hn, Category.assoc]

#print axioms compactAdditiveImageAugmentation_deck

end

end MumfordUpstream.CubicDeligneAdditiveOrientation
