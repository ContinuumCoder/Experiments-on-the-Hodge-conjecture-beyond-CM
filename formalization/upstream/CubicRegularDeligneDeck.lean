import MumfordUpstream.CubicRegularAugmentationQuotient
import MumfordUpstream.RationalDeligneImageCohomologyDeck
import MumfordUpstream.CubicSignOrientation
import MumfordUpstream.CubicRegularSigns
import MumfordUpstream.OpenDeckRestriction

/-! # The actual geometric deck maps agree on the two regular orientation quotients -/

namespace MumfordUpstream.CubicRegularDeligneDeck

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicRegularSigns
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicNormalSupportSheaf
open MumfordUpstream.CubicRegularAugmentationQuotient MumfordUpstream.CubicSignOrientation
open MumfordUpstream.RationalDeligneImageCohomologyDeck MumfordUpstream.OpenDeckRestriction

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

private abbrev C := ModuleCat.{0} ℚ
local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance qDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private abbrev X := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop
private abbrev Z := compactWitnessTop
private abbrev Z₀ := cubicRegularTop
private abbrev f : Z ⟶ X := TopCat.ofHom ⟨witnessInclusion, witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev j := compactWitnessRegularInclusion
private abbrev k := U.inclusion'
private abbrev hj := compactWitnessRegularInclusion_isOpenEmbedding
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev E₀ : W ≅ W := TopCat.isoOfHomeo ambientRegularSignHomeomorphism
private abbrev S : Z ≅ Z := TopCat.isoOfHomeo compactWitnessInvolution
private abbrev S₀ : Z₀ ≅ Z₀ := TopCat.isoOfHomeo compactWitnessRegularInvolution
private abbrev hS : j ≫ S.hom = S₀.hom ≫ j := compactWitnessRegularInclusion_equivariant.symm
private theorem hE : f ≫ E.hom = S.hom ≫ f := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  exact fun x => (witnessInclusion_equivariant x).symm

private abbrev R := TopCat.Sheaf.pullback C k
private abbrev P := rationalSheafPushforward E.hom
private abbrev P₀ := rationalSheafPushforward E₀.hom
private abbrev H := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0
private abbrev A := constantRationalSheaf X
private abbrev N := ambientDivisorCohomologySheaf 2
private abbrev L := H.obj ((derivedRationalPushforward f).obj compactWitnessDeligneComplex)
private abbrev t := openDeckTopologicalPullbackIso U E E₀ ambientRegularInclusion_equivariant

private def localDeck {F : RationalSheaves X} (f : F ⟶ P.obj F) : R.obj F ⟶ P₀.obj (R.obj F) :=
  R.map f ≫ t.hom.app F

private theorem localDeck_square {F G : RationalSheaves X} (f : F ⟶ G)
    (a : F ⟶ P.obj F) (b : G ⟶ P.obj G) (h : f ≫ b = a ≫ P.map f) :
    R.map f ≫ localDeck b = localDeck a ≫ P₀.map (R.map f) := by
  have h' : R.map (P.map f) ≫ t.hom.app G = t.hom.app F ≫ P₀.map (R.map f) :=
    t.hom.naturality f
  change R.map f ≫ (R.map b ≫ t.hom.app G) = (R.map a ≫ t.hom.app F) ≫ P₀.map (R.map f)
  rw [← Category.assoc, ← R.map_comp, h, R.map_comp, Category.assoc, h', Category.assoc]

/-- The genuine deck action on the normal support line restricted to the regular open. -/
def compactRegularNormalDeck : R.obj N ⟶ P₀.obj (R.obj N) :=
  localDeck (signRelativeSheafPullback 2)

/-- The genuine deck action on the closed Deligne image's regular cohomology sheaf. -/
def compactRegularDeligneDeck : R.obj L ⟶ P₀.obj (R.obj L) :=
  localDeck (deligneImageCohomologyDeck j hj f 4 S₀ S E hS hE)

/-- The regular comparison between normal support and intrinsic Deligne
cohomology intertwines their actual geometric deck maps. -/
theorem compactRegularNormalizedDeligneOrientationIso_deck :
    compactRegularNormalizedDeligneOrientationIso.hom ≫ compactRegularDeligneDeck =
      compactRegularNormalDeck ≫ P₀.map compactRegularNormalizedDeligneOrientationIso.hom := by
  let p := R.map compactCubicOrientationMap
  let q := R.map compactDeligneImageAugmentationH0
  let s := localDeck (constantSheafRestriction E.hom)
  let a := compactRegularNormalizedDeligneOrientationIso.hom
  have hp : p ≫ compactRegularNormalDeck = s ≫ P₀.map p :=
    localDeck_square _ _ _ compactCubicOrientationMap_sign
  have hq : q ≫ compactRegularDeligneDeck = s ≫ P₀.map q :=
    localDeck_square _ _ _ (deligneImageAugmentationH0_deck j hj f 4 S₀ S E hS hE (by decide))
  have h : p ≫ a = q := compactRegularNormalizedDeligneOrientationIso_comm
  let : Epi p := compactRegularNormalOrientation_epi
  apply (cancel_epi p).mp
  change p ≫ (a ≫ compactRegularDeligneDeck) = p ≫ (compactRegularNormalDeck ≫ P₀.map a)
  calc
    _ = q ≫ compactRegularDeligneDeck := by rw [← Category.assoc, h]
    _ = s ≫ P₀.map q := hq
    _ = (s ≫ P₀.map p) ≫ P₀.map a := by rw [← h, P₀.map_comp, Category.assoc]
    _ = _ := by rw [← hp, Category.assoc]

#print axioms compactRegularNormalizedDeligneOrientationIso_deck

end

end MumfordUpstream.CubicRegularDeligneDeck
