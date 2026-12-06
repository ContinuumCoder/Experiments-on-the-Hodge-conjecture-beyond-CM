import MumfordUpstream.CubicFamilyOrientationDeck
import MumfordUpstream.InvariantOpenDerivedSupportBetti
import MumfordUpstream.DerivedExactTruncationNaturality

/-! The moving cubic's ordinary relative Betti deck map agrees with
the actual supported injective model, and preserves its lower truncation. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.InvariantOpenDerivedSupportBetti
open MumfordUpstream.InvariantOpenSupportQuasiIso MumfordUpstream.InvariantOpenRelativeBettiDeck
open MumfordUpstream.AdditiveGlobalDeck
open MumfordUpstream.DerivedExactTruncation MumfordUpstream.DerivedExactTruncationNaturality
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev X := ambientTop
private abbrev A (Y : TopCat.{0}) := Y.Sheaf Ab
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev O (q : CubicPlaneParameter) := cubicFamilyComplement q

local instance derived (Y : TopCat.{0}) : HasDerivedCategory (A Y) := HasDerivedCategory.standard _
local instance familyDerivedSupportAmbientDerived : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance addDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance P_additive : P.Additive where map_add := by intros; rfl
local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ V : Opens X, ParacompactSpace V := compactAmbient_open_paracompact

private def ambientDeckSheafEquiv : A X ≌ A X :=
  CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))

local instance : P.IsEquivalence := ambientDeckSheafEquiv.isEquivalence_functor

private abbrev D := P.rightDerivedFunctorPlus
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance familyDerivedSupportSectionsAdditive : Γ.Additive :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive (X := X)
private abbrev QD := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
private abbrev t := DerivedCategory.Plus.TStructure.t (C := A X)
set_option backward.defeqAttrib.useBackward false in
theorem cubicFamilySupportedInjectiveComplex_isStrictlyGE (q : CubicPlaneParameter) :
    CochainComplex.IsStrictlyGE (supportedInjectiveComplex X (O q)) 0 := by
  let : (sheafSectionsSupportedOutside X (O q)).Additive := ⟨by
    intro F G f g
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [sheafSectionsSupportedOutside,Preadditive.comp_add]⟩
  change CochainComplex.IsStrictlyGE (((sheafSectionsSupportedOutside X (O q)).mapHomologicalComplex (.up ℤ)).obj
    (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)) 0
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  have hI := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
  exact (sheafSectionsSupportedOutside X (O q)).map_isZero ((CochainComplex.isStrictlyGE_iff _ 0).mp hI n hn)

private abbrev K (q : CubicPlaneParameter) : CochainComplex.Plus (A X) :=
  ⟨supportedInjectiveComplex X (O q), ⟨0,cubicFamilySupportedInjectiveComplex_isStrictlyGE q⟩⟩
private abbrev L (q : CubicPlaneParameter) := QD.obj (K q)

theorem cubicFamilyDeck_preimage_complement (q : CubicPlaneParameter) :
    (Opens.map E.hom).obj (O q) = O q := by
  ext x
  change E.hom x ∉ range (cubicFamilyClosedInclusion q) ↔ x ∉ range (cubicFamilyClosedInclusion q)
  rw [cubicFamilyClosedInclusion_range]
  exact not_congr (ambientSign_mem_cubicAnalyticLocus_iff _ x)

/-- The genuine ordinary relative Betti comparison computes the same
geometric pullback on the moving supported injective model. -/
theorem cubicFamilyRelativeBettiToDerivedSupport_deck (q : CubicPlaneParameter) (n : ℕ) :
    UQ.map (cubicFamilyRelativeDeck q n) ≫ (relativeBettiDerivedSupportIso X (O q) n
      compactAmbient_contractibleOpenBasis).hom =
    (relativeBettiDerivedSupportIso X (O q) n compactAmbient_contractibleOpenBasis).hom ≫
      invariantOpenDerivedSupportDeck X (O q) n E (cubicFamilyDeck_preimage_complement q) :=
  relativeBettiDerivedSupportIso_deck X (O q) n compactAmbient_contractibleOpenBasis E
    (cubicFamilyDeck_preimage_complement q)

/-- The geometric pullback of the actual support complex along the
covering involution before taking global sections. -/
def cubicFamilyDerivedSupportDeckIso (q : CubicPlaneParameter) : L q ≅ D.obj (L q) := by
  let e := invariantOpenSupportedInjectiveDeck E (O q) (cubicFamilyDeck_preimage_complement q)
  let u := P.rightDerivedFunctorPlusUnit.app (K q)
  let : IsIso (QD.map e) := Localization.inverts QD (CochainComplex.Plus.quasiIso _) e
    (invariantOpenSupportedInjectiveDeck_quasiIso E (O q) (cubicFamilyDeck_preimage_complement q))
  let : IsIso u := isIso_rightDerivedUnit_of_exact P (K q)
  exact asIso (QD.map e ≫ u)

def cubicFamilyDerivedSupportTruncDeckIso (q : CubicPlaneParameter) (n : ℤ) :
    (t.truncLE n).obj (L q) ≅ D.obj ((t.truncLE n).obj (L q)) :=
  (t.truncLE n).mapIso (cubicFamilyDerivedSupportDeckIso q) ≪≫ (rightDerivedExactTruncLEIso P (L q) n).symm

/-- The actual lower support truncation inclusion is equivariant. -/
theorem cubicFamilyDerivedSupportTruncDeck_square (q : CubicPlaneParameter) (n : ℤ) :
    (cubicFamilyDerivedSupportTruncDeckIso q n).hom ≫ D.map ((t.truncLEι n).app (L q)) =
      (t.truncLEι n).app (L q) ≫ (cubicFamilyDerivedSupportDeckIso q).hom := by
  let a := rightDerivedExactTruncLEIso P (L q) n
  let d := (cubicFamilyDerivedSupportDeckIso q).hom
  let F := t.truncLE n
  let i := (t.truncLEι n).app (L q)
  let j := (t.truncLEι n).app (D.obj (L q))
  have h₁ : a.inv ≫ D.map i = j := by
    rw [← rightDerivedExactTruncLEIso_hom_comp_ι P (L q) n, Iso.inv_hom_id_assoc]
  have h₂ : F.map d ≫ j = i ≫ d := (t.truncLEι n).naturality d
  change (F.map d ≫ a.inv) ≫ D.map i = i ≫ d
  exact (Category.assoc _ _ _).trans ((congrArg (F.map d ≫ ·) h₁).trans h₂)

private abbrev PΓ := Γ.rightDerivedFunctorPlus
private abbrev lower (q : CubicPlaneParameter) (n : ℤ) := (t.truncLE n).obj (L q)

/-- The geometric endomorphism on additive hypercohomology of the lower
support truncation, formed using its actual deck pullback. -/
def cubicFamilyLowerSupportDeck (q : CubicPlaneParameter) (n : ℕ) (cutoff : ℤ) :
    (H n).obj (PΓ.obj (lower q cutoff)) ⟶ (H n).obj (PΓ.obj (lower q cutoff)) :=
  (H n).map (PΓ.map (cubicFamilyDerivedSupportTruncDeckIso q cutoff).hom ≫
    (additiveDerivedGlobalPushforwardIso E).hom.app (lower q cutoff))

/-- The comparison from the lower supported complex to the genuine
ordinary relative Betti group. -/
def cubicFamilyLowerSupportToRelative (q : CubicPlaneParameter) (n : ℕ) (cutoff : ℤ) :
    (H n).obj (PΓ.obj (lower q cutoff)) ⟶ UQ.obj (relativeSingularCohomology Q X (O q : Set X) n) :=
  (H n).map (PΓ.map ((t.truncLEι cutoff).app (L q))) ≫
    (relativeBettiDerivedSupportIso X (O q) n compactAmbient_contractibleOpenBasis).inv

set_option maxHeartbeats 1600000 in
/-- The inclusion of lower support into the ordinary relative group
intertwines the two independently defined geometric deck maps. -/
theorem cubicFamilyLowerSupportToRelative_deck (q : CubicPlaneParameter) (n : ℕ) (cutoff : ℤ) :
    cubicFamilyLowerSupportDeck q n cutoff ≫ cubicFamilyLowerSupportToRelative q n cutoff =
      cubicFamilyLowerSupportToRelative q n cutoff ≫ UQ.map (cubicFamilyRelativeDeck q n) := by
  let β := relativeBettiDerivedSupportIso X (O q) n compactAmbient_contractibleOpenBasis
  let a := (cubicFamilyDerivedSupportTruncDeckIso q cutoff).hom
  let d := (cubicFamilyDerivedSupportDeckIso q).hom
  let s := additiveDerivedGlobalPushforwardIso E
  let i := (t.truncLEι cutoff).app (L q)
  let r := UQ.map (cubicFamilyRelativeDeck q n)
  let g := invariantOpenDerivedSupportDeck X (O q) n E (cubicFamilyDeck_preimage_complement q)
  have hg : β.inv ≫ r = g ≫ β.inv := by
    have h := cubicFamilyRelativeBettiToDerivedSupport_deck q n
    change r ≫ β.hom = β.hom ≫ g at h
    apply (cancel_mono β.hom).mp
    rw [Category.assoc, h, β.inv_hom_id_assoc, Category.assoc, β.inv_hom_id, Category.comp_id]
  have ha : a ≫ D.map i = i ≫ d := cubicFamilyDerivedSupportTruncDeck_square q cutoff
  have hs : s.hom.app (lower q cutoff) ≫ PΓ.map i = PΓ.map (D.map i) ≫ s.hom.app (L q) :=
    (s.hom.naturality i).symm
  have hr : (PΓ.map a ≫ s.hom.app (lower q cutoff)) ≫ PΓ.map i =
      PΓ.map i ≫ (PΓ.map d ≫ s.hom.app (L q)) := by
    rw [Category.assoc, hs, ← Category.assoc, ← PΓ.map_comp, ha, PΓ.map_comp, Category.assoc]
  have he : cubicFamilyLowerSupportDeck q n cutoff ≫ (H n).map (PΓ.map i) =
      (H n).map (PΓ.map i) ≫ g :=
    ((H n).map_comp _ _).symm.trans ((congrArg (H n).map hr).trans ((H n).map_comp _ _))
  change cubicFamilyLowerSupportDeck q n cutoff ≫ ((H n).map (PΓ.map i) ≫ β.inv) =
    ((H n).map (PΓ.map i) ≫ β.inv) ≫ r
  rw [← Category.assoc,he,Category.assoc,← hg,← Category.assoc]

#print axioms cubicFamilyRelativeBettiToDerivedSupport_deck
#print axioms cubicFamilyDerivedSupportTruncDeck_square
#print axioms cubicFamilyLowerSupportToRelative_deck

end

end MumfordUpstream.CubicAmbientTopology
