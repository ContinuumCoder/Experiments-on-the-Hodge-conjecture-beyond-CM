import MumfordUpstream.CubicSingularOrientationDeck
import MumfordUpstream.SupportedInjectiveCohomologyDeck

/-! # The complex normal orientation in the native supported injective model -/

namespace MumfordUpstream.CubicInjectiveOrientationDeck

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Support
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicSingularOrientationDeck MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularSheafDeck

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev Ab := AddCommGrpCat.{0}
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev G := rationalSheafForget X
private abbrev I (U : Opens X) := supportedInjectiveComplex X U
private abbrev S (U : Opens X) := supportedSingularComplex X U
private abbrev O' := (Opens.map E.hom).obj O
private abbrev h := ambientDeck_preimage_complement
private abbrev f (U : Opens X) :=
  SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X compactAmbient_contractibleOpenBasis U
private abbrev H (U : Opens X) := homologyMap (f U) (2 : ℤ)

local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ U : Opens X, ParacompactSpace U := compactAmbient_open_paracompact

/-- The relative Betti sheaf comparison in the same supported injective resolution
used by the lower truncation of the Deligne complex. -/
def compactRelativeToSupportedInjectiveCohomologySheafIso (n : ℕ) :
    G.obj (ambientDivisorCohomologySheaf n) ≅ (I O).homology (n : ℤ) :=
  relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact O n ≪≫
    asIso (homologyMap (f O) (n : ℤ))

/-- The actual constant normal orientation in the native supported injective resolution. -/
def compactSupportedInjectiveOrientation : G.obj (constantRationalSheaf X) ⟶ (I O).homology 2 :=
  compactSupportedSingularOrientation ≫ H O

/-- The intrinsic geometry induces this map of the supported injective cohomology sheaf. -/
def compactSupportedInjectiveDeck (n : ℕ) : (I O).homology (n : ℤ) ⟶
    P.obj ((I O).homology (n : ℤ)) :=
  supportedInjectiveCohomologyDeck E O n ≫
    P.map (eqToHom (congrArg (fun U => (I U).homology (n : ℤ)) h))

private theorem homologyMap_eqToHom {U V : Opens X} (hUV : U = V) :
    H U ≫ eqToHom (congrArg (fun U => (I U).homology 2) hUV) =
    eqToHom (congrArg (fun U => (S U).homology 2) hUV) ≫ H V := by
  subst V
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The geometric pullback of the supported injective resolution fixes the
positive complex normal orientation in its degree-two cohomology sheaf. -/
theorem compactSupportedInjectiveOrientation_deck :
    compactSupportedInjectiveOrientation ≫ compactSupportedInjectiveDeck 2 =
      G.map (constantSheafRestriction E.hom) ≫ P.map compactSupportedInjectiveOrientation := by
  let a := compactSupportedSingularOrientation
  let b := G.map (constantSheafRestriction E.hom)
  let s := supportedCohomologyDeck O 2 E
  let t := supportedInjectiveCohomologyDeck E O 2
  let c := eqToHom (congrArg (fun U => (S U).homology 2) h)
  let d := eqToHom (congrArg (fun U => (I U).homology 2) h)
  have hs : H O ≫ t = s ≫ P.map (H O') :=
    supportedSingularToInjectiveCohomologyDeck_square E O 2
      compactAmbient_contractibleOpenBasis compactAmbient_contractibleOpenBasis
  have he : H O' ≫ d = c ≫ H O := homologyMap_eqToHom h
  have ho : a ≫ (s ≫ P.map c) = b ≫ P.map a := compactSupportedSingularOrientation_deck
  change (a ≫ H O) ≫ (t ≫ P.map d) = b ≫ P.map (a ≫ H O)
  calc
    _ = a ≫ (H O ≫ t) ≫ P.map d := by simp only [Category.assoc]
    _ = a ≫ s ≫ P.map (H O' ≫ d) := by rw [hs, P.map_comp]; simp only [Category.assoc]
    _ = (a ≫ (s ≫ P.map c)) ≫ P.map (H O) := by rw [he, P.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [ho, P.map_comp, Category.assoc]

#print axioms compactSupportedInjectiveOrientation_deck

end

end MumfordUpstream.CubicInjectiveOrientationDeck
