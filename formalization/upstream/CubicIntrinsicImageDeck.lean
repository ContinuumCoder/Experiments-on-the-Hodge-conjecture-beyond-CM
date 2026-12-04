import MumfordUpstream.CubicAmbientTopology
import MumfordUpstream.CubicHodgeReduction
import MumfordUpstream.DerivedDeligneImageAugmentation
import MumfordUpstream.RationalDerivedGlobalImageDeck

/-! # The closed-image action on the intrinsic cubic intersection cohomology -/

namespace MumfordUpstream.CubicIntrinsicImageDeck

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.DerivedDeligneImageAugmentation
open MumfordUpstream.RationalDerivedGlobalImageDeck MumfordUpstream.RationalDerivedGlobalRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 830000

private abbrev M := ModuleCat.{0} ℚ
local instance sheafDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance moduleDerived : HasDerivedCategory M := HasDerivedCategory.standard _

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

private abbrev R := derivedRationalPushforward f
private abbrev A := compactWitnessDeligneComplex
private abbrev D := R.obj A
private abbrev Γ := derivedRationalGlobalSections
private abbrev H := DerivedCategory.Plus.homologyFunctor M 4
private abbrev δ := deligneImageHomeomorphismIso j hj f 4 S₀ S E hS hE

/-- Degree-four ambient cohomology of the actual closed Deligne image is the
intrinsic rational degree-four intersection cohomology of the compact cubic. -/
def compactClosedImageIH4Iso : H.obj ((Γ X).obj D) ≅ compactWitnessIH4 :=
  H.mapIso ((rationalDerivedSectionsImageIso f).app A)

/-- The action on the closed image is induced by the ambient deck homeomorphism
and the intrinsic Deligne action along the closed inclusion. -/
def compactClosedImageIH4Deck : H.obj ((Γ X).obj D) ⟶ H.obj ((Γ X).obj D) :=
  H.map ((derivedRationalGlobalSectionsPushforwardIso E).inv.app D ≫ (Γ X).map δ.hom)

/-- The genuine ambient closed-image action recovers the intrinsic rational
intersection-cohomology action of the compact witness. -/
theorem compactClosedImageIH4Iso_deck (x : H.obj ((Γ X).obj D)) :
    compactClosedImageIH4Iso.hom (compactClosedImageIH4Deck x) =
      compactWitnessSignIH4 (compactClosedImageIH4Iso.hom x) := by
  let θ := (rationalDerivedSectionsImageIso f).hom.app A
  let z := (deligneComplexHomeomorphismIso j j hj hj S₀ S hS 4).hom
  let a := (derivedRationalGlobalSectionsPushforwardIso E).inv.app D
  let b := (derivedRationalGlobalSectionsPushforwardIso S).inv.app A
  have h : a ≫ (Γ X).map δ.hom ≫ θ = θ ≫ b ≫ (Γ Z).map z :=
    rationalDerivedSectionsImageIso_geometricAction f S E hE A z
  have p : H.map (a ≫ (Γ X).map δ.hom) ≫ H.map θ = H.map θ ≫ H.map (b ≫ (Γ Z).map z) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map ((Category.assoc _ _ _).trans h)).trans (H.map_comp _ _))
  have hx := ConcreteCategory.congr_hom p x
  change H.map θ (H.map (a ≫ (Γ X).map δ.hom) x) =
    H.map (b ≫ (Γ Z).map z) (H.map θ x) at hx
  exact hx

#print axioms compactClosedImageIH4Iso_deck

end

end MumfordUpstream.CubicIntrinsicImageDeck
