import MumfordUpstream.CubicDeligneAdditiveOrientation
import MumfordUpstream.AdditiveConstantDeckFamily
import MumfordUpstream.PureDerivedPullback
import MumfordUpstream.SupportCoefficientNormalization

/-! # The ambient additive augmentation uses the canonical constant coefficient family -/

namespace MumfordUpstream.CubicDeligneConstantFamily

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open Mumford.SingleDegreeNormalization
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicDeligneAdditiveOrientation
open MumfordUpstream.AdditiveConstantDeckFamily MumfordUpstream.PureDerivedPullback
open MumfordUpstream.RationalAdditiveDeck MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedSingleTransportCohomology MumfordUpstream.RationalDeligneImageCohomologyDeck
open MumfordUpstream.SupportCoefficientNormalization
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS := X.Sheaf Ab
private abbrev RS := RationalSheaves X
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev Q := rationalSheafPushforward E.hom
private abbrev V := rationalSheafForget X
private abbrev Cst : Ab ⥤ AS := constantSheaf (Opens.grothendieckTopology X) Ab
local instance asD : HasDerivedCategory AS := HasDerivedCategory.standard _
local instance rsD : HasDerivedCategory RS := HasDerivedCategory.standard _
local instance abD : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance cstAdd : Cst.Additive := inferInstanceAs ((constantSheaf (Opens.grothendieckTopology X) Ab).Additive)
local instance pAdd : P.Additive where map_add := by intros; rfl
local instance qAdd : Q.Additive where map_add := by intros; rfl
local instance qEquiv : Q.IsEquivalence := (rationalSheafPushforwardEquivalence E).isEquivalence_functor
local instance pEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor
local instance cstLeft : Cst.IsLeftAdjoint := (constantSheafAdj (Opens.grothendieckTopology X) Ab
  (isTerminalTop : IsTerminal (⊤ : Opens X))).isLeftAdjoint
local instance cstLimits : PreservesFiniteLimits Cst :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const (Opens X)ᵒᵖ ⋙ presheafToSheaf (Opens.grothendieckTopology X) Ab))

private abbrev A := constantRationalComplex X
private abbrev B := V.rightDerivedFunctorPlus.obj A
private abbrev q := AddCommGrpCat.of ℚ
private abbrev K := (DerivedCategory.Plus.singleFunctor Ab 0).obj q
private abbrev R := Cst.rightDerivedFunctorPlus
private abbrev D := R.obj K
private abbrev F := P.rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor AS 0
private abbrev HQ := DerivedCategory.Plus.homologyFunctor RS 0
private abbrev HAb := DerivedCategory.Plus.homologyFunctor Ab 0
private abbrev c := Cst.obj q
private abbrev u := (singleCohomologyIso AS 0).app c
private abbrev v := rationalSheafForgetConstantIso X
private abbrev w := (singleCohomologyIso RS 0).app (constantRationalSheaf X)
private abbrev z := (singleCohomologyIso Ab 0).app q

private def bIso : B ≅ (DerivedCategory.Plus.singleFunctor AS 0).obj c := rightDerivedSingleTransport V v 0
private def dIso : D ≅ (DerivedCategory.Plus.singleFunctor AS 0).obj c := rightDerivedSingleTransport Cst (Iso.refl c) 0
/-- The actual ambient additive constant complex agrees with the derived constant functor in degree zero. -/
def compactConstantFamilyComparison : B ≅ D := bIso ≪≫ dIso.symm
private abbrev compare := compactConstantFamilyComparison
private abbrev uB := H.mapIso bIso ≪≫ u
private abbrev uD := H.mapIso dIso ≪≫ u
private abbrev χ := (derivedExactCohomologyNatIso P 0).hom
private abbrev dB := compactAdditiveImageConstantDeck
private abbrev dD := (derivedAdditiveConstantDeckNatIso E).hom.app K

private theorem additiveConstant_normalized :
    H.map dB ≫ χ.app B ≫ P.map uB.hom = uB.hom ≫ constantRestriction E.hom q := by
  let σ := (derivedRationalPushforwardConstantIso E).inv
  let s := (derivedExactCohomologyNatIso V 0).hom.app A
  let t := (derivedExactCohomologyNatIso Q 0).hom.app A
  let a := constantSheafRestriction E.hom
  let h := constantRestriction E.hom q
  let η := rationalSheafForgetPushforwardIso E.hom
  have hu : uB.hom = s ≫ V.map w.hom ≫ v.hom := rightDerivedSingleTransport_cohomology V v 0
  have hb : H.map dB ≫ χ.app B ≫ P.map s = s ≫ V.map (HQ.map σ ≫ t) ≫ η.hom.app (HQ.obj A) :=
    forgetGeometricDeck_cohomology E σ 0
  have hq : w.inv ≫ HQ.map σ ≫ t = a ≫ Q.map w.inv := constantDerivedDeck_normalized E
  have hq' : (HQ.map σ ≫ t) ≫ Q.map w.hom = w.hom ≫ a := by
    apply (cancel_epi w.inv).mp
    calc
      _ = (w.inv ≫ HQ.map σ ≫ t) ≫ Q.map w.hom := by simp only [Category.assoc]
      _ = (a ≫ Q.map w.inv) ≫ Q.map w.hom := congrArg (· ≫ Q.map w.hom) hq
      _ = _ := by
        have hw : Q.map w.inv ≫ Q.map w.hom = 𝟙 _ := (Q.mapIso w).inv_hom_id
        rw [Category.assoc, hw, w.inv_hom_id_assoc]
        exact Category.comp_id _
  have hn : η.hom.app (HQ.obj A) ≫ P.map (V.map w.hom) = V.map (Q.map w.hom) ≫ η.hom.app (constantRationalSheaf X) :=
    (η.hom.naturality w.hom).symm
  have hforget : V.map a ≫ η.hom.app (constantRationalSheaf X) ≫ P.map v.hom = v.hom ≫ h :=
    rationalConstantRestriction_forget E.hom
  rw [hu, P.map_comp, P.map_comp]
  calc
    _ = (H.map dB ≫ χ.app B ≫ P.map s) ≫ P.map (V.map w.hom) ≫ P.map v.hom := by simp only [Category.assoc]
    _ = s ≫ V.map (HQ.map σ ≫ t) ≫ (η.hom.app (HQ.obj A) ≫ P.map (V.map w.hom)) ≫ P.map v.hom := by
      rw [hb]; simp only [Category.assoc]
    _ = s ≫ V.map ((HQ.map σ ≫ t) ≫ Q.map w.hom) ≫ η.hom.app (constantRationalSheaf X) ≫ P.map v.hom := by
      rw [hn]; simp only [Category.assoc, V.map_comp]
    _ = s ≫ V.map w.hom ≫ (V.map a ≫ η.hom.app (constantRationalSheaf X) ≫ P.map v.hom) := by
      rw [hq', V.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [hforget]; simp only [Category.assoc]; rfl

private theorem familyConstant_normalized :
    H.map dD ≫ χ.app D ≫ P.map uD.hom = uD.hom ≫ constantRestriction E.hom q := by
  let s := (derivedExactCohomologyNatIso Cst 0).hom.app K
  let d := (additiveConstantDeckNatIso E).hom
  have hu : uD.hom = s ≫ Cst.map z.hom := by
    have t : uD.hom = s ≫ Cst.map z.hom ≫ 𝟙 c := rightDerivedSingleTransport_cohomology Cst (Iso.refl c) 0
    exact t.trans (congrArg (s ≫ ·) (Category.comp_id _))
  have hd : H.map dD ≫ χ.app D ≫ P.map s = s ≫ d.app (HAb.obj K) :=
    derivedAdditiveConstantDeckNatIso_cohomology E K 0
  have h : d.app (HAb.obj K) ≫ P.map (Cst.map z.hom) = Cst.map z.hom ≫ constantRestriction E.hom q :=
    (d.naturality z.hom).symm
  rw [hu, P.map_comp]
  calc
    _ = (H.map dD ≫ χ.app D ≫ P.map s) ≫ P.map (Cst.map z.hom) := by simp only [Category.assoc]
    _ = s ≫ (d.app (HAb.obj K) ≫ P.map (Cst.map z.hom)) := by rw [hd, Category.assoc]
    _ = _ := by rw [h, Category.assoc]

private theorem B_isGE : B.IsGE 0 :=
  (DerivedCategory.Plus.TStructure.t (C := AS)).isGE_of_iso bIso.symm 0
private theorem B_isLE : B.IsLE 0 :=
  (DerivedCategory.Plus.TStructure.t (C := AS)).isLE_of_iso bIso.symm 0

private def familyDeckPureIso : F.obj D ≅ (DerivedCategory.Plus.singleFunctor AS 0).obj (P.obj c) :=
  F.mapIso dIso ≪≫ rightDerivedSingleTransport P (Iso.refl _) 0

/-- The actual additive constant complex maps equivariantly to the natural
constant-coefficient family in degree zero. -/
theorem compactConstantFamilyComparison_deck : compare.hom ≫ dD = dB ≫ F.map compare.hom := by
  let h := DerivedCategory.Plus.TStructure.t (C := AS)
  let : B.IsGE 0 := B_isGE
  let : B.IsLE 0 := B_isLE
  let : (F.obj D).IsGE 0 := h.isGE_of_iso familyDeckPureIso.symm 0
  let : (F.obj D).IsLE 0 := h.isLE_of_iso familyDeckPureIso.symm 0
  have hc : H.map compare.hom ≫ uD.hom = uB.hom := by
    change H.map (bIso.hom ≫ dIso.inv) ≫ H.map dIso.hom ≫ u.hom = H.map bIso.hom ≫ u.hom
    calc
      _ = H.map (bIso.hom ≫ dIso.inv ≫ dIso.hom) ≫ u.hom := by simp only [H.map_comp, Category.assoc]
      _ = _ := by rw [dIso.inv_hom_id, Category.comp_id]
  exact pureDerivedPullback_of_cohomology P 0 dB dD compare.hom uB uD (constantRestriction E.hom q)
    additiveConstant_normalized familyConstant_normalized hc

#print axioms compactConstantFamilyComparison_deck

end

end MumfordUpstream.CubicDeligneConstantFamily
