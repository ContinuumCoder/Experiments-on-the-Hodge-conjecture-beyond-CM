import MumfordUpstream.CubicFamilyDerivedSupportDeck
import MumfordUpstream.CubicSupportOrientationCohomology
import MumfordUpstream.RelativeOpenPullbackCast

/-! The positive normal orientation is compatible with the deck map
on the moving cubic's actual supported injective model. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SingularResolutionDeck
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.DerivedExplicitCohomology
open MumfordUpstream.InvariantOpenSupportSheafCohomology MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicSupportExcision
open MumfordUpstream.SupportedSingularCohomologySheaf MumfordUpstream.SupportedSingularSheafDeck
open MumfordUpstream.RelativeOpenPullbackCast MumfordUpstream.InvariantOpenCohomologyDeck
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh := X.Sheaf Ab
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev V := rationalSheafForget X
private abbrev O (q : CubicPlaneParameter) := cubicFamilyComplement q
private abbrev O' (q : CubicPlaneParameter) := (Opens.map E.hom).obj (O q)
private abbrev h (q : CubicPlaneParameter) := cubicFamilyDeck_preimage_complement q
private abbrev Z (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev I (U : Opens X) := supportedInjectiveComplex X U
private abbrev S (U : Opens X) := supportedSingularComplex X U
private abbrev f (U : Opens X) := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X compactAmbient_contractibleOpenBasis U
private abbrev H (U : Opens X) := homologyMap (f U) (2 : ℤ)

local instance : T2Space X := compactAmbient_t2Space
local instance : ∀ U : Opens X, ParacompactSpace U := compactAmbient_open_paracompact
local instance supportOrientationDerived (Y : TopCat.{0}) : HasDerivedCategory (Y.Sheaf Ab) := HasDerivedCategory.standard _
local instance familySupportOrientationAmbientDerived : HasDerivedCategory ASh := HasDerivedCategory.standard _
local instance supportOrientationDeckAdditive : P.Additive where map_add := by intros; rfl
local instance P_equivalence : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor

private abbrev singularIso (q : CubicPlaneParameter) :=
  relativeBettiToSupportedCohomologySheafIso X compactAmbient_open_paracompact (O q) 2
private abbrev singOri (q : CubicPlaneParameter) := V.map (cubicFamilyOrientationMap q) ≫ (singularIso q).hom
private abbrev singDeck (q : CubicPlaneParameter) := invariantOpenSupportedCohomologyDeck E (O q) 2 (h q)

private theorem familyRelativeSheafDeck_eq (q : CubicPlaneParameter) :
    cubicFamilyRelativeSheafDeck q = invariantOpenRelativeSheafDeck E (O q) 2 (h q) := by
  let hZ := (cubicFamilyClosedInclusion_isClosedEmbedding q).isClosed_range
  exact relativeSupportSheafPullback_eq_open E.hom hZ hZ (h q) (cubicFamilyAmbientDeck_mapsTo_complement q) 2

private theorem singOri_deck (q : CubicPlaneParameter) :
    singOri q ≫ singDeck q = V.map (constantSheafRestriction E.hom) ≫ P.map (singOri q) := by
  let a := V.map (cubicFamilyOrientationMap q)
  let b := V.map (constantSheafRestriction E.hom)
  let r := cubicFamilyRelativeSheafDeck q
  let s := (singularIso q).hom
  let t := singDeck q
  have h₁ : s ≫ t = V.map r ≫ P.map s :=
    (invariantOpenSupportedCohomologyDeck_square E (O q) 2 compactAmbient_open_paracompact (h q)).trans
      (congrArg (fun d => V.map d ≫ P.map s) (familyRelativeSheafDeck_eq q).symm)
  have h₂ : a ≫ V.map r = b ≫ P.map a :=
    (V.map_comp _ _).symm.trans ((congrArg V.map (cubicFamilyOrientationMap_deck q)).trans (V.map_comp _ _))
  change (a ≫ s) ≫ t = b ≫ P.map (a ≫ s)
  calc
    _ = a ≫ (s ≫ t) := Category.assoc _ _ _
    _ = (a ≫ V.map r) ≫ P.map s := (congrArg (a ≫ ·) h₁).trans (Category.assoc _ _ _).symm
    _ = (b ≫ P.map a) ≫ P.map s := congrArg (· ≫ P.map s) h₂
    _ = _ := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (P.map_comp _ _).symm)

def cubicFamilySupportedInjectiveOrientation (q : CubicPlaneParameter) :
    V.obj (constantRationalSheaf X) ⟶ (I (O q)).homology 2 := singOri q ≫ H (O q)

def cubicFamilySupportedInjectiveH2Deck (q : CubicPlaneParameter) :
    (I (O q)).homology 2 ⟶ P.obj ((I (O q)).homology 2) :=
  supportedInjectiveCohomologyDeck E (O q) 2 ≫ P.map (eqToHom (congrArg (fun U => (I U).homology (2 : ℤ)) (h q)))

private theorem homologyMap_eqToHom {U V : Opens X} (hUV : U = V) :
    H U ≫ eqToHom (congrArg (fun U => (I U).homology 2) hUV) =
    eqToHom (congrArg (fun U => (S U).homology 2) hUV) ≫ H V := by
  subst V
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

/-- The supported injective cohomology orientation is the complex
normal orientation and is preserved by the actual moving deck map. -/
theorem cubicFamilySupportedInjectiveOrientation_deck (q : CubicPlaneParameter) :
    cubicFamilySupportedInjectiveOrientation q ≫ cubicFamilySupportedInjectiveH2Deck q =
      V.map (constantSheafRestriction E.hom) ≫ P.map (cubicFamilySupportedInjectiveOrientation q) := by
  let a := singOri q
  let b := V.map (constantSheafRestriction E.hom)
  let s := supportedCohomologyDeck (O q) 2 E
  let t := supportedInjectiveCohomologyDeck E (O q) 2
  let c := eqToHom (congrArg (fun U => (S U).homology 2) (h q))
  let d := eqToHom (congrArg (fun U => (I U).homology 2) (h q))
  have hs : H (O q) ≫ t = s ≫ P.map (H (O' q)) :=
    supportedSingularToInjectiveCohomologyDeck_square E (O q) 2 compactAmbient_contractibleOpenBasis compactAmbient_contractibleOpenBasis
  have he : H (O' q) ≫ d = c ≫ H (O q) := homologyMap_eqToHom (h q)
  have ho : a ≫ (s ≫ P.map c) = b ≫ P.map a := singOri_deck q
  change (a ≫ H (O q)) ≫ (t ≫ P.map d) = b ≫ P.map (a ≫ H (O q))
  calc
    _ = a ≫ (H (O q) ≫ t) ≫ P.map d := by simp only [Category.assoc]
    _ = a ≫ s ≫ P.map (H (O' q) ≫ d) := by rw [hs,P.map_comp]; simp only [Category.assoc]
    _ = (a ≫ (s ≫ P.map c)) ≫ P.map (H (O q)) := by rw [he,P.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [ho,Category.assoc,← P.map_comp]

private abbrev K (q : CubicPlaneParameter) : CochainComplex.Plus ASh := ⟨I (O q), ⟨0,cubicFamilySupportedInjectiveComplex_isStrictlyGE q⟩⟩
private abbrev QD := DerivedCategory.Plus.Q (C := ASh)
private abbrev T := DerivedCategory.Plus.TStructure.t (C := ASh)
private abbrev L (q : CubicPlaneParameter) := QD.obj (K q)
private abbrev J (q : CubicPlaneParameter) := (T.truncLE 5).obj (L q)
private abbrev j (q : CubicPlaneParameter) := (T.truncLEι 5).app (L q)
private abbrev HH := DerivedCategory.Plus.homologyFunctor ASh 2
private abbrev c (q : CubicPlaneParameter) := (DerivedCategory.homologyFunctorFactors ASh 2).app (K q).obj
private abbrev χ := (derivedExactCohomologyNatIso P 2).hom

private theorem supportedDerivedDeck_homology (q : CubicPlaneParameter) :
    HH.map (cubicFamilyDerivedSupportDeckIso q).hom ≫ χ.app (L q) ≫ P.map (c q).hom =
      (c q).hom ≫ cubicFamilySupportedInjectiveH2Deck q := by
  let a := invariantOpenSupportedInjectiveDeck E (O q) (h q)
  have hQ := derivedExplicitImage_cohomology P a 2
  have hS : homologyMap a.hom 2 ≫ (((K q).obj.sc 2).mapHomologyIso P).hom =
      cubicFamilySupportedInjectiveH2Deck q := invariantOpenSupportedInjectiveDeck_cohomology E (O q) (h q) 2
  change HH.map (QD.map a ≫ P.rightDerivedFunctorPlusUnit.app (K q)) ≫ χ.app (L q) ≫ P.map (c q).hom = _
  rw [hQ,hS]

def cubicFamilySupportH2Iso (q : CubicPlaneParameter) : HH.obj (J q) ≅ (I (O q)).homology 2 :=
  (@asIso _ _ _ _ (HH.map (j q)) (truncLEι_cohomology_isIso (L q) 5 2 (by decide))) ≪≫ c q

def cubicFamilySupportOrientation (q : CubicPlaneParameter) : V.obj (constantRationalSheaf X) ⟶ HH.obj (J q) :=
  cubicFamilySupportedInjectiveOrientation q ≫ (cubicFamilySupportH2Iso q).inv

def cubicFamilyRelativeToSupportedInjectiveH2Iso (q : CubicPlaneParameter) :
    V.obj (cubicFamilyRelativeSheaf q 2) ≅ (I (O q)).homology 2 :=
  by
    have hf := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex_quasiIso X
      compactAmbient_contractibleOpenBasis (O q)
    let : IsIso (H (O q)) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hf.quasiIsoAt (2 : ℤ))
    exact singularIso q ≪≫ asIso (H (O q))

def cubicFamilyTruncationToRelativeH2Iso (q : CubicPlaneParameter) :
    HH.obj (J q) ≅ V.obj (cubicFamilyRelativeSheaf q 2) :=
  cubicFamilySupportH2Iso q ≪≫ (cubicFamilyRelativeToSupportedInjectiveH2Iso q).symm

theorem cubicFamilyTruncationToRelativeH2Iso_orientation (q : CubicPlaneParameter) :
    cubicFamilySupportOrientation q ≫ (cubicFamilyTruncationToRelativeH2Iso q).hom =
      V.map (cubicFamilyOrientationMap q) := by
  let h := cubicFamilySupportH2Iso q
  let e := cubicFamilyRelativeToSupportedInjectiveH2Iso q
  change ((V.map (cubicFamilyOrientationMap q) ≫ (singularIso q).hom ≫ H (O q)) ≫ h.inv) ≫
      h.hom ≫ e.inv = _
  simp only [Category.assoc, h.inv_hom_id_assoc]
  change V.map (cubicFamilyOrientationMap q) ≫ e.hom ≫ e.inv = _
  simp only [e.hom_inv_id,Category.comp_id]

/-- The degree-two map of the actual lower support truncation preserves the
positive complex normal orientation. -/
theorem cubicFamilySupportOrientation_deck (q : CubicPlaneParameter) :
    cubicFamilySupportOrientation q ≫ HH.map (cubicFamilyDerivedSupportTruncDeckIso q 5).hom ≫ χ.app (J q) =
      V.map (constantSheafRestriction E.hom) ≫ P.map (cubicFamilySupportOrientation q) := by
  let a := (cubicFamilyDerivedSupportTruncDeckIso q 5).hom
  let b := (cubicFamilyDerivedSupportDeckIso q).hom
  let p := cubicFamilySupportH2Iso q
  let v := cubicFamilySupportedInjectiveOrientation q
  let F := P.rightDerivedFunctorPlus
  have h₁ : a ≫ F.map (j q) = j q ≫ b := cubicFamilyDerivedSupportTruncDeck_square q 5
  have h₂ : HH.map (F.map (j q)) ≫ χ.app (L q) = χ.app (J q) ≫ P.map (HH.map (j q)) := χ.naturality (j q)
  have h₃ : HH.map a ≫ χ.app (J q) ≫ P.map p.hom = p.hom ≫ cubicFamilySupportedInjectiveH2Deck q := by
    change HH.map a ≫ χ.app (J q) ≫ P.map (HH.map (j q) ≫ (c q).hom) =
      (HH.map (j q) ≫ (c q).hom) ≫ cubicFamilySupportedInjectiveH2Deck q
    rw [P.map_comp]
    calc
      _ = HH.map a ≫ (χ.app (J q) ≫ P.map (HH.map (j q))) ≫ P.map (c q).hom := by simp only [Category.assoc]
      _ = HH.map (a ≫ F.map (j q)) ≫ χ.app (L q) ≫ P.map (c q).hom := by rw [← h₂,HH.map_comp]; simp only [Category.assoc]
      _ = HH.map (j q) ≫ (HH.map b ≫ χ.app (L q) ≫ P.map (c q).hom) := by rw [h₁,HH.map_comp]; simp only [Category.assoc]
      _ = _ := by rw [supportedDerivedDeck_homology]; simp only [Category.assoc]
  apply (cancel_mono (P.mapIso p).hom).mp
  change ((v ≫ p.inv) ≫ HH.map a ≫ χ.app (J q)) ≫ P.map p.hom =
    (V.map (constantSheafRestriction E.hom) ≫ P.map (v ≫ p.inv)) ≫ P.map p.hom
  have h₄ : P.map (v ≫ p.inv) ≫ P.map p.hom = P.map v := by
    rw [← P.map_comp,Category.assoc,p.inv_hom_id,Category.comp_id]
  calc
    _ = v ≫ p.inv ≫ (HH.map a ≫ χ.app (J q) ≫ P.map p.hom) := by simp only [Category.assoc]
    _ = v ≫ cubicFamilySupportedInjectiveH2Deck q := by rw [h₃,p.inv_hom_id_assoc]
    _ = _ := by rw [cubicFamilySupportedInjectiveOrientation_deck,Category.assoc,h₄]

#print axioms cubicFamilySupportedInjectiveOrientation_deck
#print axioms cubicFamilySupportOrientation_deck
#print axioms cubicFamilyTruncationToRelativeH2Iso_orientation

end

end MumfordUpstream.CubicAmbientTopology
