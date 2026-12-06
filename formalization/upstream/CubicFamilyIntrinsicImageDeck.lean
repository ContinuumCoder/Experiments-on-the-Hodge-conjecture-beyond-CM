import MumfordUpstream.CubicFamilyRegularAmbient
import MumfordUpstream.CubicIntrinsicImageDeck

/-! The actual closed Deligne image of every moving cubic carries the
intrinsic rational degree-four sign action. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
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
private abbrev Z (q : CubicPlaneParameter) := cubicFamilyTop q
private abbrev j (q : CubicPlaneParameter) := cubicFamilyOpenInclusion q
private abbrev hj (q : CubicPlaneParameter) := cubicFamilyOpenInclusion_isOpenEmbedding q
private abbrev f (q : CubicPlaneParameter) := cubicFamilyClosedInclusion q
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev S (q : CubicPlaneParameter) : Z q ≅ Z q := TopCat.isoOfHomeo (cubicFamilyFibreInvolution q)
private abbrev S₀ (q : CubicPlaneParameter) : cubicFamilyRegularTop q ≅ cubicFamilyRegularTop q :=
  TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)
private theorem hS (q : CubicPlaneParameter) : j q ≫ (S q).hom = (S₀ q).hom ≫ j q := rfl
private theorem hE (q : CubicPlaneParameter) : f q ≫ E.hom = (S q).hom ≫ f q := rfl

private abbrev R (q : CubicPlaneParameter) := derivedRationalPushforward (f q)
private abbrev A (q : CubicPlaneParameter) := deligneComplex (j q) (hj q) 4
private abbrev Γ := derivedRationalGlobalSections
private abbrev H := DerivedCategory.Plus.homologyFunctor M 4

def cubicFamilyClosedDeligneImage (q : CubicPlaneParameter) := (R q).obj (A q)

private abbrev δ (q : CubicPlaneParameter) :=
  deligneImageHomeomorphismIso (j q) (hj q) (f q) 4 (S₀ q) (S q) E (hS q) (hE q)

abbrev cubicFamilyClosedImageSheafDeckIso (q : CubicPlaneParameter) := (δ q).symm

/-- The augmentation of the moving closed Deligne image by ambient constants. -/
def cubicFamilyClosedImageAugmentation (q : CubicPlaneParameter) :
    constantRationalComplex X ⟶ cubicFamilyClosedDeligneImage q :=
  deligneImageConstantAugmentation (j q) (hj q) (f q) 4 (by decide)

theorem cubicFamilyClosedImageAugmentation_deck (q : CubicPlaneParameter) :
    cubicFamilyClosedImageAugmentation q ≫ (cubicFamilyClosedImageSheafDeckIso q).hom =
      (derivedRationalPushforwardConstantIso E).inv ≫ (derivedRationalPushforward E.hom).map
        (cubicFamilyClosedImageAugmentation q) := by
  let t := δ q
  let a := cubicFamilyClosedImageAugmentation q
  let σ := (derivedRationalPushforwardConstantIso E).inv
  let W := derivedRationalPushforward E.hom
  have h : σ ≫ W.map a ≫ t.hom = a :=
    deligneImageConstantAugmentation_deck (j q) (hj q) (f q) 4 (S₀ q) (S q) E (hS q) (hE q) (by decide)
  exact (Iso.comp_inv_eq t).mpr (h.symm.trans (Category.assoc _ _ _).symm)

/-- Ambient hypercohomology of the actual closed Deligne sheaf is the
intrinsic degree-four intersection group of the moving fibre. -/
def cubicFamilyClosedImageIH4Iso (q : CubicPlaneParameter) :
    H.obj ((Γ X).obj (cubicFamilyClosedDeligneImage q)) ≅ cubicFamilyIntersectionCohomology q 4 :=
  H.mapIso ((rationalDerivedSectionsImageIso (f q)).app (A q))

def cubicFamilyClosedImageIH4Deck (q : CubicPlaneParameter) :
    H.obj ((Γ X).obj (cubicFamilyClosedDeligneImage q)) ⟶ H.obj ((Γ X).obj (cubicFamilyClosedDeligneImage q)) :=
  H.map ((derivedRationalGlobalSectionsPushforwardIso E).inv.app (cubicFamilyClosedDeligneImage q) ≫ (Γ X).map (δ q).hom)

/-- The ambient closed-image action is the intrinsic covering involution. -/
theorem cubicFamilyClosedImageIH4Iso_deck (q : CubicPlaneParameter) (x : H.obj ((Γ X).obj (cubicFamilyClosedDeligneImage q))) :
    (cubicFamilyClosedImageIH4Iso q).hom (cubicFamilyClosedImageIH4Deck q x) =
      cubicFamilyIH4Sign q ((cubicFamilyClosedImageIH4Iso q).hom x) := by
  let θ := (rationalDerivedSectionsImageIso (f q)).hom.app (A q)
  let z := (deligneComplexHomeomorphismIso (j q) (j q) (hj q) (hj q) (S₀ q) (S q) (hS q) 4).hom
  let a := (derivedRationalGlobalSectionsPushforwardIso E).inv.app (cubicFamilyClosedDeligneImage q)
  let b := (derivedRationalGlobalSectionsPushforwardIso (S q)).inv.app (A q)
  have h : a ≫ (Γ X).map (δ q).hom ≫ θ = θ ≫ b ≫ (Γ (Z q)).map z :=
    rationalDerivedSectionsImageIso_geometricAction (f q) (S q) E (hE q) (A q) z
  have p : H.map (a ≫ (Γ X).map (δ q).hom) ≫ H.map θ = H.map θ ≫ H.map (b ≫ (Γ (Z q)).map z) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map ((Category.assoc _ _ _).trans h)).trans (H.map_comp _ _))
  exact ConcreteCategory.congr_hom p x

/-- The pullback in the opposite direction gives the same action, because
the intrinsic covering symmetry has order two. -/
theorem cubicFamilyClosedImageIH4Iso_inverse_deck (q : CubicPlaneParameter)
    (x : H.obj ((Γ X).obj (cubicFamilyClosedDeligneImage q))) :
    let A := cubicFamilyClosedDeligneImage q
    let u := (Γ X).map (cubicFamilyClosedImageSheafDeckIso q).hom ≫ (derivedRationalGlobalSectionsPushforwardIso E).hom.app A
    (cubicFamilyClosedImageIH4Iso q).hom (H.map u x) = cubicFamilyIH4Sign q ((cubicFamilyClosedImageIH4Iso q).hom x) := by
  intro A u
  let v := (derivedRationalGlobalSectionsPushforwardIso E).inv.app A ≫ (Γ X).map (δ q).hom
  let a := (derivedRationalGlobalSectionsPushforwardIso E).app A
  have h : u ≫ v = 𝟙 _ := by
    change ((Γ X).map (δ q).inv ≫ a.hom) ≫ a.inv ≫ (Γ X).map (δ q).hom = _
    simp only [Category.assoc, a.hom_inv_id_assoc, ← Functor.map_comp, (δ q).inv_hom_id]
    exact (Γ X).map_id _
  have hy : cubicFamilyClosedImageIH4Deck q (H.map u x) = x := by
    have h₁ : H.map u ≫ H.map v = 𝟙 _ := by rw [← H.map_comp,h,H.map_id]
    exact ConcreteCategory.congr_hom h₁ x
  have hz := cubicFamilyClosedImageIH4Iso_deck q (H.map u x)
  rw [hy] at hz
  exact (cubicFamilyIH4Sign_involutive q _).symm.trans (congrArg (cubicFamilyIH4Sign q) hz.symm)

#print axioms cubicFamilyClosedImageIH4Iso_deck
#print axioms cubicFamilyClosedImageIH4Iso_inverse_deck
#print axioms cubicFamilyClosedImageAugmentation_deck

end

end MumfordUpstream.CubicAmbientTopology
