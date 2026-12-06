import MumfordUpstream.CubicFamilyShiftedOrientation
import MumfordUpstream.CubicFamilySupportOrientationCohomology
import MumfordUpstream.CubicFamilySupportUniqueness
import MumfordUpstream.LocalOrientationDeckDetection
import MumfordUpstream.RationalCoefficientFullFaithfulness

/-! The normal orientation fixes the comparison of the moving cubic's
lower supported complex with its actual closed Deligne image. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.DerivedOpenSupport
open MumfordUpstream.CubicSupportExcision MumfordUpstream.NativeSupportInjectiveModel
open MumfordUpstream.CubicDeligneShiftedOrientation MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.CubicRegularAugmentationQuotient
open MumfordUpstream.OpenDeckRestriction MumfordUpstream.LocalOrientationDeckDetection
open MumfordUpstream.RationalCoefficientFullFaithfulness MumfordUpstream.RationalAdditiveDeck
open MumfordUpstream.RationalTopologicalDirectImage MumfordUpstream.SupportCoefficientNormalization
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev AS (Y : TopCat.{0}) := Y.Sheaf Ab
local instance normalizedSupportAmbientDerived (Y : TopCat.{0}) : HasDerivedCategory (AS Y) := HasDerivedCategory.standard _
local instance normalizedSupportRationalDerived (Y : TopCat.{0}) : HasDerivedCategory (RationalSheaves Y) := HasDerivedCategory.standard _
local instance normalizedSupportExactAmbientDerived : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance normalizedSupportExactRationalDerived : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance normalizedSupportRationalSheafify (Y : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology Y) C := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance normalizedSupportRationalFilteredColimits : PreservesFilteredColimitsOfSize.{0,0} (forget C) :=
  preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _

private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev W (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev EW (q : CubicPlaneParameter) : TopCat.of (U q) ≅ TopCat.of (U q) := TopCat.isoOfHomeo (cubicFamilyAmbientRegularDeck q)
private abbrev V := rationalSheafForget X
private abbrev R (q : CubicPlaneParameter) := (U q).isOpenEmbedding.sheafPullback Ab
private abbrev J (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (U q).inclusion'
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev Q (q : CubicPlaneParameter) := TopCat.Sheaf.pushforward Ab (EW q).hom
private abbrev H := DerivedCategory.Plus.homologyFunctor (AS X) 2
private abbrev t := DerivedCategory.Plus.TStructure.t (C := AS X)
private abbrev T (q : CubicPlaneParameter) := (t.truncLE 5).obj (supportedInjectiveModel X (cubicFamilyComplement q))
private abbrev D (q : CubicPlaneParameter) := cubicFamilyShiftedAdditiveImage q
private abbrev N (q : CubicPlaneParameter) := cubicFamilyRelativeSheaf q 2
private abbrev L (q : CubicPlaneParameter) := (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0).obj (cubicFamilyClosedDeligneImage q)
private abbrev p (q : CubicPlaneParameter) := cubicFamilySupportOrientation q
private abbrev σ := rationalSheafForgetConstantIso X
private abbrev d (q : CubicPlaneParameter) := σ.hom ≫ cubicFamilyShiftedDeligneOrientation q
private abbrev constant := constantRationalSheaf X
private abbrev a (q : CubicPlaneParameter) := cubicFamilyOrientationMap q
private abbrev b (q : CubicPlaneParameter) := cubicFamilyDeligneAugmentationH0 q

local instance normalizedSupportPAdditive : P.Additive where map_add := by intros; rfl
local instance normalizedSupportPIsEquiv : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor
local instance normalizedSupportRAdditive (q : CubicPlaneParameter) : (R q).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X (U q)
local instance normalizedSupportRLimits (q : CubicPlaneParameter) :
    PreservesFiniteLimits (R q) := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteLimits X (U q)
local instance normalizedSupportRColimits (q : CubicPlaneParameter) :
    PreservesFiniteColimits (R q) := OpenRestriction.TopCat.openSheafRestriction_preservesFiniteColimits X (U q)
local instance normalizedSupportVAdditive : V.Additive where map_add := by intros; rfl
local instance normalizedSupportClosedAdditive (q : CubicPlaneParameter) : (rationalSheafPushforward (cubicFamilyClosedInclusion q)).Additive where
  map_add := by intros; rfl
local instance (priority := 2000) normalizedSupportDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev HR (q : CubicPlaneParameter) := (R q).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor (AS (W q)) 2
private abbrev cT := cubicFamilyTruncationToRelativeH2Iso
private abbrev cD := cubicFamilyShiftedDeligneH2Iso
private abbrev τ := σ ≪≫ compactShiftedDeligneConstantScalarIso
private def s : constant ≅ constant := (rationalSheafForget_fullyFaithful X).preimageIso τ

private def coefficientRestrictionIso (q : CubicPlaneParameter) : V ⋙ R q ≅ J q ⋙ rationalSheafForget (W q) :=
  (Iso.refl (V ⋙ R q)) ≪≫ Functor.isoWhiskerRight ((U q).isOpenEmbedding.sheafPullbackIso C).symm (rationalSheafForget (W q))

private theorem targetOrientation (q : CubicPlaneParameter) : d q ≫ (cD q).hom = V.map (s.hom ≫ b q) := by
  have hs : V.map s.hom = τ.hom := (rationalSheafForget_fullyFaithful X).map_preimage τ.hom
  change (σ.hom ≫ cubicFamilyShiftedDeligneOrientation q) ≫ (cD q).hom = _
  rw [Category.assoc,cubicFamilyShiftedDeligneOrientation_compare,V.map_comp,hs]
  exact (Category.assoc _ _ _).symm

private theorem targetOrientation_deck (q : CubicPlaneParameter) :
    d q ≫ H.map (cubicFamilyShiftedAdditiveDeck q) ≫ (derivedExactCohomologyNatIso P 2).hom.app (D q) =
      V.map (constantSheafRestriction E.hom) ≫ P.map (d q) := by
  let c := constantRestriction E.hom (AddCommGrpCat.of ℚ)
  have h : σ.hom ≫ c = V.map (constantSheafRestriction E.hom) ≫ P.map σ.hom := by
    have he := rationalConstantRestriction_forget E.hom
    change V.map (constantSheafRestriction E.hom) ≫ 𝟙 _ ≫ P.map σ.hom = σ.hom ≫ c at he
    rw [Category.id_comp] at he
    exact he.symm
  change (σ.hom ≫ cubicFamilyShiftedDeligneOrientation q) ≫ H.map (cubicFamilyShiftedAdditiveDeck q) ≫ _ = _
  rw [Category.assoc,cubicFamilyShiftedDeligneOrientation_deck,← Category.assoc,h,P.map_comp,Category.assoc]

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))

include hJ in
private theorem normalizedQuotients (x : W q) :
    (IsIso ((rationalStalkFunctor x).map ((J q).map (a q))) ∧ IsIso ((rationalStalkFunctor x).map ((J q).map (s.hom ≫ b q)))) ∨
      (IsZero ((rationalStalkFunctor x).obj ((J q).obj (N q))) ∧ IsZero ((rationalStalkFunctor x).obj ((J q).obj (L q)))) := by
  rcases cubicFamilyRegularOrientationQuotients q (le_of_eq hJ) x with h | h
  · let O := J q ⋙ rationalStalkFunctor x
    let : IsIso (O.map (b q)) := h.2
    refine .inl ⟨h.1, ?_⟩
    change IsIso (O.map (s.hom ≫ b q))
    rw [O.map_comp]
    infer_instance
  · exact .inr h

private def quotientComparison : (J q).obj (N q) ≅ (J q).obj (L q) :=
  moduleSheafLocalQuotientIso ((J q).map (a q)) ((J q).map (s.hom ≫ b q)) (normalizedQuotients q hJ)

private theorem quotientComparison_comm : (J q).map (a q) ≫ (quotientComparison q hJ).hom = (J q).map (s.hom ≫ b q) :=
  moduleSheafLocalQuotientIso_comm _ _ _

private def orientedRegularComparison : (HR q).obj (T q) ≅ (HR q).obj (D q) :=
  let h := derivedExactCohomologyNatIso (R q) 2
  let η := coefficientRestrictionIso q
  let e := h.app (T q) ≪≫ (R q).mapIso (cT q) ≪≫ η.app (N q)
  let d := h.app (D q) ≪≫ (R q).mapIso (cD q) ≪≫ η.app (L q)
  e ≪≫ (rationalSheafForget (W q)).mapIso (quotientComparison q hJ) ≪≫ d.symm

private def shiftedComparison : T q ≅ D q := by
  let I := derivedRationalPushforward (cubicFamilyClosedInclusion q)
  let G := V.rightDerivedFunctorPlus
  let A := deligneComplex (cubicFamilyOpenInclusion q) (cubicFamilyOpenInclusion_isOpenEmbedding q) 4
  exact cubicFamilyAdditiveSupportDeligneIso q hJ ≪≫ G.mapIso ((I.commShiftIso (-2 : ℤ)).app A) ≪≫
    ((G.commShiftIso (-2 : ℤ)).app (cubicFamilyClosedDeligneImage q))

def cubicFamilyNormalizedSupportDeligneIso : T q ≅ D q :=
  (cubicFamilySupportComparison_normalized q hJ (shiftedComparison q hJ) (orientedRegularComparison q hJ)).val

/-- The normalized comparison carries the geometric normal orientation
to the Deligne orientation after deleting the two marked centers. -/
theorem cubicFamilyNormalizedSupportDeligneIso_regularOrientation :
    (R q).map (p q) ≫ (R q).map (H.map (cubicFamilyNormalizedSupportDeligneIso q hJ).hom) = (R q).map (d q) := by
  let F := R q
  let G := rationalSheafForget (W q)
  let η := (coefficientRestrictionIso q).hom
  let h := (derivedExactCohomologyNatIso F 2).hom
  let e := (cubicFamilyNormalizedSupportDeligneIso q hJ).hom
  let z := (quotientComparison q hJ).hom
  have h₀ : (HR q).map e = (orientedRegularComparison q hJ).hom :=
    (cubicFamilySupportComparison_normalized q hJ (shiftedComparison q hJ) (orientedRegularComparison q hJ)).property
  have h₁ : F.map (H.map e) ≫ F.map (cD q).hom ≫ η.app (L q) = F.map (cT q).hom ≫ η.app (N q) ≫ G.map z := by
    apply (cancel_epi (h.app (T q))).mp
    have he : (HR q).map e ≫ h.app (D q) = h.app (T q) ≫ F.map (H.map e) := h.naturality e
    rw [← Category.assoc (h.app (T q)),← he,Category.assoc,h₀]
    let c₀ := (derivedExactCohomologyNatIso F 2).app (D q)
    let c₁ := F.mapIso (cD q)
    let c₂ := (coefficientRestrictionIso q).app (L q)
    change ((h.app (T q) ≫ F.map (cT q).hom ≫ η.app (N q)) ≫ G.map z ≫ c₂.inv ≫ c₁.inv ≫ c₀.inv) ≫
      c₀.hom ≫ c₁.hom ≫ c₂.hom = _
    simp only [Category.assoc,c₀.inv_hom_id_assoc,c₁.inv_hom_id_assoc,c₂.inv_hom_id]
    exact congrArg (fun m => h.app (T q) ≫ F.map (cT q).hom ≫ η.app (N q) ≫ m) (Category.comp_id (G.map z))
  let c := F.mapIso (cD q) ≪≫ (coefficientRestrictionIso q).app (L q)
  apply (cancel_mono c.hom).mp
  have hP : F.map (p q) ≫ F.map (cT q).hom = F.map (V.map (a q)) := by rw [← F.map_comp,cubicFamilyTruncationToRelativeH2Iso_orientation]
  have hQ : F.map (d q) ≫ F.map (cD q).hom = F.map (V.map (s.hom ≫ b q)) := by rw [← F.map_comp,targetOrientation]
  have hA : F.map (V.map (a q)) ≫ η.app (N q) = η.app constant ≫ G.map ((J q).map (a q)) := η.naturality (a q)
  have hB : F.map (V.map (s.hom ≫ b q)) ≫ η.app (L q) = η.app constant ≫ G.map ((J q).map (s.hom ≫ b q)) := η.naturality (s.hom ≫ b q)
  change (F.map (p q) ≫ F.map (H.map e)) ≫ F.map (cD q).hom ≫ η.app (L q) = F.map (d q) ≫ F.map (cD q).hom ≫ η.app (L q)
  calc
    _ = F.map (p q) ≫ (F.map (H.map e) ≫ F.map (cD q).hom ≫ η.app (L q)) := by simp only [Category.assoc]
    _ = (F.map (p q) ≫ F.map (cT q).hom) ≫ η.app (N q) ≫ G.map z := by rw [h₁]; simp only [Category.assoc]
    _ = η.app constant ≫ G.map ((J q).map (a q) ≫ z) := by rw [hP,← Category.assoc,hA,G.map_comp,Category.assoc]
    _ = _ := by rw [quotientComparison_comm,← hB,← Category.assoc,hQ]

include hJ in
private theorem regularOrientation_epi : Epi ((R q).map (p q)) := by
  let η := coefficientRestrictionIso q
  let F := R q
  let e := F.mapIso (cT q) ≪≫ η.app (N q)
  let G := rationalSheafForget (W q)
  let : Epi ((J q).map (a q)) := cubicFamilyRegularNormalOrientation_epi q (le_of_eq hJ)
  let : G.PreservesEpimorphisms := inferInstanceAs ((rationalSheafForget (W q)).PreservesEpimorphisms)
  let : Epi (G.map ((J q).map (a q))) := G.map_epi _
  have h : F.map (p q) ≫ e.hom = η.hom.app constant ≫ G.map ((J q).map (a q)) := by
    change F.map (p q) ≫ F.map (cT q).hom ≫ η.hom.app (N q) = _
    rw [← Category.assoc,← F.map_comp,cubicFamilyTruncationToRelativeH2Iso_orientation]
    exact η.hom.naturality (a q)
  let : Epi (F.map (p q) ≫ e.hom) := h ▸ inferInstance
  have he : (F.map (p q) ≫ e.hom) ≫ e.inv = F.map (p q) := by
    rw [Category.assoc,e.hom_inv_id]
    exact Category.comp_id _
  exact he ▸ (show Epi ((F.map (p q) ≫ e.hom) ≫ e.inv) from inferInstance)

set_option maxHeartbeats 4000000 in
/-- The ambient derived comparison for the moving cubic intertwines
the actual deck morphisms already before taking global sections. -/
theorem cubicFamilyNormalizedSupportDeligneIso_deck :
    (cubicFamilyNormalizedSupportDeligneIso q hJ).hom ≫ cubicFamilyShiftedAdditiveDeck q =
      (cubicFamilyDerivedSupportTruncDeckIso q 5).hom ≫ P.rightDerivedFunctorPlus.map (cubicFamilyNormalizedSupportDeligneIso q hJ).hom := by
  let d₀ := cubicFamilyShiftedAdditiveDeck q
  let : IsIso d₀ := cubicFamilyShiftedAdditiveDeck_isIso q
  let e := @asIso _ _ _ _ d₀ inferInstance
  let : Epi ((R q).map (p q)) := regularOrientation_epi q hJ
  let η := openDeckRestrictionIso (U q) E (EW q) (cubicFamilyAmbientRegularDeck_square q) Ab
  have h := restrictedDerivedDeckSquare_of_orientation P (R q) (Q q) η 2 (cubicFamilyNormalizedSupportDeligneIso q hJ).hom
    (cubicFamilyDerivedSupportTruncDeckIso q 5).hom d₀ (V.map (constantSheafRestriction E.hom)) (p q) (d q)
    (cubicFamilySupportOrientation_deck q) (targetOrientation_deck q)
    (cubicFamilyNormalizedSupportDeligneIso_regularOrientation q hJ)
  exact cubicFamilySupportDeck_of_regularH2 q hJ (cubicFamilyNormalizedSupportDeligneIso q hJ) e h

#print axioms cubicFamilyNormalizedSupportDeligneIso_regularOrientation
#print axioms cubicFamilyNormalizedSupportDeligneIso_deck

end

end MumfordUpstream.CubicAmbientTopology
