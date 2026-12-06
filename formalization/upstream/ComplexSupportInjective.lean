import MumfordUpstream.LocalSupportInjective
import MumfordUpstream.BoundedBelowShortExactTriangle

/-! Open localization for the complex constant coefficients, using the
same normalized comparison of restricted and independent injective resolutions. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open CategoryTheory.Pretriangulated
open TopCat.Sheaf
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf
open MumfordUpstream.LocalSupportInjective (openPushforward_quasiIso_of_flasque)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

def complexConstantInjectiveComplex (X : TopCat.{0}) : CochainComplex (ASh X) ℤ :=
  (OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X
    (AddCommGrpCat.of ℂ)).cocomplex.extend ComplexShape.embeddingUpNat

instance complexConstantInjectiveComplex_isStrictlyGE (X : TopCat.{0}) :
    (complexConstantInjectiveComplex X).IsStrictlyGE 0 := by
  unfold complexConstantInjectiveComplex
  infer_instance

instance complexConstantInjectiveComplex_injective (X : TopCat.{0}) (n : ℤ) :
    Injective ((complexConstantInjectiveComplex X).X n) :=
  OAI.Algebra.Homology.LiftToInjective.CochainComplex.injective_extend_nat _
    (OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)).injective n

private abbrev cAb := AddCommGrpCat.of ℂ
private abbrev inj (X : TopCat.{0}) := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X cAb
private abbrev extendNat := ComplexShape.embeddingUpNat
abbrev complexSupportConstant (X : TopCat.{0}) := (constantSheaf (Opens.grothendieckTopology X) Ab).obj cAb
abbrev complexSupportPushforward {X Y : TopCat.{0}} (f : X ⟶ Y) := pushforward Ab f

theorem complexSupportPushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (complexSupportPushforward f).Additive :=
  ⟨by intros; rfl⟩

/-- Restriction of the constant sheaf placed in nonnegative degree zero. -/
def complexConstantRestrictionNat {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  (CochainComplex.single₀ (ASh Y)).map (SheafCohomology.TopCat.Sheaf.constantRestriction f cAb) ≫
    (HomologicalComplex.singleMapHomologicalComplex (complexSupportPushforward f) (.up ℕ) 0).inv.app
      (complexSupportConstant X)

abbrev complexSupportPushedExtension {X Y : TopCat.{0}} (f : X ⟶ Y) (K : CochainComplex (ASh X) ℕ) :=
  @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    _ _ _ _ _ _ _ _ (complexSupportPushforward f) (complexSupportPushforward_additive f) _ _ _ _ K extendNat

private abbrev addOpenPushforward {X : TopCat.{0}} (U : Opens X) := pushforward Ab U.inclusion'
private theorem addOpenPushforward_additive {X : TopCat.{0}} (U : Opens X) : (addOpenPushforward U).Additive where
  map_add := by intros; rfl
private abbrev restrictedResolution (X : TopCat.{0}) (U : Opens X) :=
  OpenInjectiveTo.TopCat.restrictedAmbientConstantResolution X U cAb

/-- The open direct image of the ambient restricted resolution compares to the
open direct image of its own injective resolution by a quasi-isomorphism. -/
def openInjectiveDirectImageComparison (X : TopCat.{0}) (U : Opens X) :=
  let K := restrictedResolution X U
  let p := addOpenPushforward U
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U cAb
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    _ _ _ _ _ _ _ _ p (addOpenPushforward_additive U) _ _ _ _ K extendNat
  e.inv ≫ (p.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.extendMap b extendNat)

instance openInjectiveDirectImageComparison_quasiIso (X : TopCat.{0}) (U : Opens X) :
    QuasiIso (openInjectiveDirectImageComparison X U) := by
  let K := restrictedResolution X U
  let L := (inj (TopCat.of U)).cocomplex
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U cAb
  let : QuasiIso b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution_quasiIso X U cAb
  let c := HomologicalComplex.extendMap b extendNat
  let : QuasiIso c := (HomologicalComplex.quasiIso_extendMap_iff b extendNat).mpr inferInstance
  have hK := FlasqueExtendNat.TopCat.extendNat_term_isFlasque K
    (OpenInjectiveTo.TopCat.restrictedAmbientConstantResolution_isFlasque X U cAb)
  have hL := FlasqueExtendNat.TopCat.extendNat_term_isFlasque L (fun n => by
    let := (inj (TopCat.of U)).injective n
    exact InjectiveFlasque.TopCat.injective_isFlasque _ _)
  let : QuasiIso (((addOpenPushforward U).mapHomologicalComplex (.up ℤ)).map c) :=
    openPushforward_quasiIso_of_flasque U c 0 0 hK hL
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    _ _ _ _ _ _ _ _ (addOpenPushforward U) (addOpenPushforward_additive U) _ _ _ _ K extendNat
  change QuasiIso (e.inv ≫ ((addOpenPushforward U).mapHomologicalComplex (.up ℤ)).map c)
  exact quasiIso_comp e.inv _

/-- The kernel of restriction of the ambient injective resolution sits in
the actual short exact sequence of sheaf complexes on the ambient space. -/
theorem supportedInjectiveResolutionShortExact (X : TopCat.{0}) (U : Opens X) :
    (DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U
      (complexConstantInjectiveComplex X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := (complexConstantInjectiveComplex X).X n
  let a := (DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F
  let : F.IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X F
  change (ShortComplex.mk (kernel.ι a) a (kernel.condition a)).ShortExact
  exact ⟨ShortComplex.kernelSequence_exact a⟩

private abbrev ambientResolution (X : TopCat.{0}) :=
  complexConstantInjectiveComplex X

private abbrev restrictionFunctor (X : TopCat.{0}) (U : Opens X) :=
  DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U

private theorem restrictionFunctorAdditive (X : TopCat.{0}) (U : Opens X) :
    (restrictionFunctor X U).Additive where
  map_add := by intros; rfl

private abbrev restrictionSequence (X : TopCat.{0}) (U : Opens X) :=
  DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U (ambientResolution X)

abbrev complexAmbientRestriction (X : TopCat.{0}) (U : Opens X) :
    complexConstantInjectiveComplex X ⟶
      ((restrictionFunctor X U).mapHomologicalComplex (.up ℤ)).obj (complexConstantInjectiveComplex X) :=
  (restrictionSequence X U).g

private abbrev openResolutionExtendIso (X : TopCat.{0}) (U : Opens X) :=
  @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso _ _ _ _ _ _ _ _
    (addOpenPushforward U) (addOpenPushforward_additive U) _ _ _ _ (inj (TopCat.of U)).cocomplex extendNat

/-- The natural augmentation from the complex constant sheaf concentrated in degree zero,
represented here by extension from the nonnegative complex. -/
abbrev constantAugmentation (X : TopCat.{0}) := HomologicalComplex.extendMap (inj X).ι extendNat

/-- Map the degreewise open restriction of the ambient injective resolution to
the direct image of the independently chosen open injective resolution. -/
def ambientRestrictionDirectImageComparison (X : TopCat.{0}) (U : Opens X) :
    ((restrictionFunctor X U).mapHomologicalComplex (.up ℤ)).obj (complexConstantInjectiveComplex X) ⟶
      ((addOpenPushforward U).mapHomologicalComplex (.up ℤ)).obj
        (complexConstantInjectiveComplex ((Opens.toTopCat X).obj U)) :=
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso _ _ _ _ _ _ _ _
    (restrictionFunctor X U) (restrictionFunctorAdditive X U) _ _ _ _ (inj X).cocomplex extendNat
  e.hom ≫ openInjectiveDirectImageComparison X U

instance ambientRestrictionDirectImageComparison_quasiIso (X : TopCat.{0}) (U : Opens X) :
    QuasiIso (ambientRestrictionDirectImageComparison X U) := by
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso _ _ _ _ _ _ _ _
    (restrictionFunctor X U) (restrictionFunctorAdditive X U) _ _ _ _ (inj X).cocomplex extendNat
  change QuasiIso (e.hom ≫ openInjectiveDirectImageComparison X U)
  exact quasiIso_comp e.hom (openInjectiveDirectImageComparison X U)

/-- Restricting the actual ambient injective resolution and comparing resolutions has
the prescribed constant-sheaf restriction as its augmentation. -/
theorem ambientRestrictionDirectImageComparison_normalized (X : TopCat.{0}) (U : Opens X) :
    constantAugmentation X ≫ (restrictionSequence X U).g ≫ ambientRestrictionDirectImageComparison X U =
    HomologicalComplex.extendMap
        ((CochainComplex.single₀ _).map (SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' cAb) ≫
          (HomologicalComplex.singleMapHomologicalComplex (addOpenPushforward U) (.up ℕ) 0).inv.app _ ≫
          ((addOpenPushforward U).mapHomologicalComplex (.up ℕ)).map (inj (TopCat.of U)).ι)
        extendNat ≫ (openResolutionExtendIso X U).inv := by
  let K := (inj X).cocomplex
  let F := restrictionFunctor X U
  let a := OpenInjectiveTo.TopCat.ambientInjectiveRestriction X U cAb
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U cAb
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso _ _ _ _ _ _ _ _
    F (restrictionFunctorAdditive X U) _ _ _ _ K extendNat
  have hg : (restrictionSequence X U).g ≫ e.hom = HomologicalComplex.extendMap a extendNat :=
    @OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_hom_naturality_from_id
      _ _ _ _ _ _ _ _ F (restrictionFunctorAdditive X U)
      (DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U) K extendNat
  have hb : openInjectiveDirectImageComparison X U =
      HomologicalComplex.extendMap (((addOpenPushforward U).mapHomologicalComplex (.up ℕ)).map b) extendNat ≫
        (openResolutionExtendIso X U).inv :=
    (@OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
      _ _ _ _ _ _ _ _ _ _ _ _ (addOpenPushforward U) (addOpenPushforward_additive U) _ _ b extendNat).symm
  change constantAugmentation X ≫ (restrictionSequence X U).g ≫ e.hom ≫
    openInjectiveDirectImageComparison X U = _
  have hh : (restrictionSequence X U).g ≫ e.hom ≫ openInjectiveDirectImageComparison X U =
      HomologicalComplex.extendMap a extendNat ≫ openInjectiveDirectImageComparison X U := by
    rw [← Category.assoc, hg]
  rw [hh, hb]
  rw [← HomologicalComplex.extendMap_comp_assoc, ← HomologicalComplex.extendMap_comp_assoc]
  change HomologicalComplex.extendMap ((inj X).ι ≫
    OpenInjectiveTo.TopCat.ambientToOpenInjectiveResolution X U cAb) extendNat ≫ _ = _
  rw [OpenInjectiveTo.TopCat.ambientAugmentation_comp_openResolution]

/-- Factor the augmentation on the open through the extended
constant sheaf before applying its injective resolution. -/
theorem ambientRestrictionDirectImageComparison_normalized_factor (X : TopCat.{0}) (U : Opens X) :
    constantAugmentation X ≫ complexAmbientRestriction X U ≫ ambientRestrictionDirectImageComparison X U =
      HomologicalComplex.extendMap (complexConstantRestrictionNat U.inclusion') extendNat ≫
        (complexSupportPushedExtension U.inclusion'
          ((CochainComplex.single₀ _).obj (complexSupportConstant ((Opens.toTopCat X).obj U)))).inv ≫
        ((complexSupportPushforward U.inclusion').mapHomologicalComplex (.up ℤ)).map
          (constantAugmentation ((Opens.toTopCat X).obj U)) := by
  let p := addOpenPushforward U
  let e := complexSupportPushedExtension U.inclusion'
    ((CochainComplex.single₀ _).obj (complexSupportConstant ((Opens.toTopCat X).obj U)))
  let l := (CochainComplex.single₀ _).map (SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' cAb)
  let t := (HomologicalComplex.singleMapHomologicalComplex p (.up ℕ) 0).inv.app
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of U)) Ab).obj cAb)
  let a := (inj (TopCat.of U)).ι
  let q := (openResolutionExtendIso X U).inv
  let m := (p.mapHomologicalComplex (.up ℕ)).map a
  have hh : HomologicalComplex.extendMap m extendNat ≫ q =
      e.inv ≫ (p.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.extendMap a extendNat) :=
    @OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
      _ _ _ _ _ _ _ _ _ _ _ _ p (addOpenPushforward_additive U) _ _ a extendNat
  rw [ambientRestrictionDirectImageComparison_normalized X U]
  change HomologicalComplex.extendMap (l ≫ t ≫ m) extendNat ≫ q =
    HomologicalComplex.extendMap (l ≫ t) extendNat ≫ e.inv ≫ _
  rw [← Category.assoc l t m, HomologicalComplex.extendMap_comp, Category.assoc, hh]
  rfl

#print axioms ambientRestrictionDirectImageComparison_normalized_factor

local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev plusQ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)

private abbrev openTop (X : TopCat.{0}) (U : Opens X) := (Opens.toTopCat X).obj U

private abbrev plusConstant (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨((CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology X) Ab).obj cAb)).extend extendNat,
    ⟨0, inferInstance⟩⟩

private abbrev plusInjective (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨ambientResolution X, ⟨0, inferInstance⟩⟩

private abbrev plusAugmentation (X : TopCat.{0}) : plusConstant X ⟶ plusInjective X := ⟨constantAugmentation X⟩

private instance plusAugmentation_isIso (X : TopCat.{0}) : IsIso ((plusQ X).map (plusAugmentation X)) :=
  Localization.inverts (plusQ X) (CochainComplex.Plus.quasiIso _) (plusAugmentation X)
    ((HomologicalComplex.quasiIso_extendMap_iff (inj X).ι extendNat).mpr (inj X).quasiIso)

abbrev additiveConstantInDerived (X : TopCat.{0}) := (plusQ X).obj (plusConstant X)

private abbrev restrictionNat (X : TopCat.{0}) (U : Opens X) :=
  (CochainComplex.single₀ _).map (SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' cAb) ≫
    (HomologicalComplex.singleMapHomologicalComplex (addOpenPushforward U) (.up ℕ) 0).inv.app _

private def additiveRestrictionOnComplex (X : TopCat.{0}) (U : Opens X)
    (P : (addOpenPushforward U).Additive) :
    plusConstant X ⟶ ((addOpenPushforward U).mapCochainComplexPlus).obj (plusConstant (openTop X U)) :=
  ⟨HomologicalComplex.extendMap (restrictionNat X U) extendNat ≫
    (@OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
      _ _ _ _ _ _ _ _ (addOpenPushforward U) P _ _ _ _
      ((CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology (openTop X U)) Ab).obj cAb)) extendNat).inv⟩

private instance openPushforwardAdditive {X : TopCat.{0}} (U : Opens X) :
    (addOpenPushforward U).Additive := addOpenPushforward_additive U

/-- The additive constant restriction followed by the canonical right-derived unit. -/
def additiveDerivedConstantRestriction (X : TopCat.{0}) (U : Opens X) :
    additiveConstantInDerived X ⟶ (addOpenPushforward U).rightDerivedFunctorPlus.obj
      (additiveConstantInDerived (openTop X U)) :=
  (plusQ X).map (additiveRestrictionOnComplex X U (addOpenPushforward_additive U)) ≫
    (addOpenPushforward U).rightDerivedFunctorPlusUnit.app (plusConstant (openTop X U))

private abbrev plusRestrictedInjective (X : TopCat.{0}) (U : Opens X) : CochainComplex.Plus (ASh X) :=
  ⟨(restrictionSequence X U).X₃, ⟨0, by
    change CochainComplex.IsStrictlyGE
      (((restrictionFunctor X U).mapHomologicalComplex (.up ℤ)).obj (ambientResolution X)) 0
    infer_instance⟩⟩

private abbrev plusRestrictedMap (X : TopCat.{0}) (U : Opens X) : plusInjective X ⟶ plusRestrictedInjective X U :=
  ⟨(restrictionSequence X U).g⟩

private abbrev plusOpenInjectiveComparison (X : TopCat.{0}) (U : Opens X) :
    plusRestrictedInjective X U ⟶ (addOpenPushforward U).mapCochainComplexPlus.obj (plusInjective (openTop X U)) :=
  ⟨ambientRestrictionDirectImageComparison X U⟩

private instance plusOpenInjectiveComparison_isIso (X : TopCat.{0}) (U : Opens X) :
    IsIso ((plusQ X).map (plusOpenInjectiveComparison X U)) :=
  Localization.inverts (plusQ X) (CochainComplex.Plus.quasiIso _) (plusOpenInjectiveComparison X U)
    (ambientRestrictionDirectImageComparison_quasiIso X U)

private theorem additiveRestriction_augments (X : TopCat.{0}) (U : Opens X) :
    plusAugmentation X ≫ plusRestrictedMap X U ≫ plusOpenInjectiveComparison X U =
      additiveRestrictionOnComplex X U (addOpenPushforward_additive U) ≫
        (addOpenPushforward U).mapCochainComplexPlus.map (plusAugmentation (openTop X U)) := by
  apply (CochainComplex.Plus.ι (ASh X)).map_injective
  let P := addOpenPushforward U
  let a := (inj (openTop X U)).ι
  let W := restrictionNat X U
  let D := (CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology (openTop X U)) Ab).obj cAb)
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    _ _ _ _ _ _ _ _ P (addOpenPushforward_additive U) _ _ _ _ D extendNat
  have h := @OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality
    _ _ _ _ _ _ _ _ _ _ _ _ P (addOpenPushforward_additive U) _ _ a extendNat
  change constantAugmentation X ≫ (restrictionSequence X U).g ≫ ambientRestrictionDirectImageComparison X U =
    (HomologicalComplex.extendMap W extendNat ≫ e.inv) ≫
      (P.mapHomologicalComplex (.up ℤ)).map (constantAugmentation (openTop X U))
  rw [ambientRestrictionDirectImageComparison_normalized, Category.assoc]
  have h' : HomologicalComplex.extendMap ((P.mapHomologicalComplex (.up ℕ)).map a) extendNat ≫
      (openResolutionExtendIso X U).inv =
    e.inv ≫ (P.mapHomologicalComplex (.up ℤ)).map (constantAugmentation (openTop X U)) := h
  rw [← h', ← HomologicalComplex.extendMap_comp_assoc]
  rfl

private def additiveDirectImageResolutionIso (X : TopCat.{0}) (U : Opens X) :
    (plusQ X).obj (plusRestrictedInjective X U) ≅
      (addOpenPushforward U).rightDerivedFunctorPlus.obj (additiveConstantInDerived (openTop X U)) := by
  let P := addOpenPushforward U
  let R := P.rightDerivedFunctorPlus
  let I := plusInjective (openTop X U)
  let a := plusAugmentation (openTop X U)
  let q := plusQ X
  let q' := plusQ (openTop X U)
  let b := q.map (plusOpenInjectiveComparison X U)
  have hu : IsIso (P.rightDerivedFunctorPlusUnit.app I) := by
    let : ∀ n, Injective (I.obj.X n) := complexConstantInjectiveComplex_injective (openTop X U)
    simp only [P.rightDerivedFunctorPlusUnit_app]
    infer_instance
  exact asIso b ≪≫ (@asIso _ _ _ _ (P.rightDerivedFunctorPlusUnit.app I) hu) ≪≫ (R.mapIso (asIso (q'.map a))).symm

set_option maxHeartbeats 2000000 in
/-- The actual independent open injective resolution computes the target of the
derived constant restriction, and the localization arrow is represented by the normalized
restriction between injective resolutions. -/
def additiveLocalizationArrowIso (X : TopCat.{0}) (U : Opens X) :
    Arrow.mk ((plusQ X).map (plusRestrictedMap X U)) ≅ Arrow.mk (additiveDerivedConstantRestriction X U) := by
  let P := addOpenPushforward U
  let R := P.rightDerivedFunctorPlus
  let u := P.rightDerivedFunctorPlusUnit
  let J := plusConstant (openTop X U)
  let I := plusInjective (openTop X U)
  let a := plusAugmentation (openTop X U)
  let q := plusQ X
  let q' := plusQ (openTop X U)
  let b := q.map (plusOpenInjectiveComparison X U)
  let e := asIso (q.map (plusAugmentation X))
  let h := additiveDirectImageResolutionIso X U
  refine Arrow.isoMk e.symm h ?_
  symm
  change q.map (plusRestrictedMap X U) ≫ h.hom = e.inv ≫ additiveDerivedConstantRestriction X U
  apply (cancel_epi e.hom).mp
  simp only [Iso.hom_inv_id_assoc]
  change q.map (plusAugmentation X) ≫ q.map (plusRestrictedMap X U) ≫ b ≫ u.app I ≫ R.map (inv (q'.map a)) =
    q.map (additiveRestrictionOnComplex X U (addOpenPushforward_additive U)) ≫ u.app J
  have hn : q.map (P.mapCochainComplexPlus.map a) ≫ u.app I = u.app J ≫ R.map (q'.map a) :=
    u.naturality a
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc (plusAugmentation X),
    additiveRestriction_augments, Functor.map_comp_assoc]
  rw [← Category.assoc (q.map (P.mapCochainComplexPlus.map a)), hn]
  simp only [Category.assoc]
  rw [← Functor.map_comp, IsIso.hom_inv_id]
  let c := q.map (additiveRestrictionOnComplex X U (addOpenPushforward_additive U))
  exact (congrArg (fun z => c ≫ u.app J ≫ z) (R.map_id (q'.obj J))).trans
    (congrArg (c ≫ ·) (Category.comp_id (u.app J)))

/-- The right leg uses the open injective comparison followed by the
right derived unit at the independent open resolution. -/
theorem additiveLocalizationArrowIso_right_factor (X : TopCat.{0}) (U : Opens X) :
    (additiveLocalizationArrowIso X U).hom.right =
      (plusQ X).map (plusOpenInjectiveComparison X U) ≫
        (addOpenPushforward U).rightDerivedFunctorPlusUnit.app (plusInjective (openTop X U)) ≫
        (addOpenPushforward U).rightDerivedFunctorPlus.map
          (inv ((plusQ (openTop X U)).map (plusAugmentation (openTop X U)))) := rfl

#print axioms additiveLocalizationArrowIso
#print axioms supportedInjectiveResolutionShortExact

end
end MumfordUpstream.ComplexSupportInjective
