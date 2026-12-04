import OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs
import OAI.AlgebraicTopology.Support.SingularCohomologySheafComparison
import OAI.AlgebraicTopology.Sheaf.OpenInjectiveTo
import OAI.AlgebraicTopology.Support.DerivedSectionsExact
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! # The flasque injective localization model on the ambient space -/

namespace MumfordUpstream.LocalSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open CategoryTheory.Pretriangulated
open TopCat.Sheaf
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}

private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

private abbrev global (X : TopCat.{0}) :=
  Sheaf.FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

/-- Direct image by an open inclusion preserves quasi-isomorphisms between bounded-below
termwise flasque complexes. On each ambient open the pushed-forward complex is the complex
of sections of the restricted coefficient sheaf on its preimage. -/
theorem openPushforward_quasiIso_of_flasque {X : TopCat.{0}} (U : Opens X)
    {I J : CochainComplex (ASh (TopCat.of U)) ℤ} (f : I ⟶ J) [QuasiIso f]
    (a b : ℤ) [I.IsStrictlyGE a] [J.IsStrictlyGE b]
    (hI : ∀ i, (I.X i).IsFlasque) (hJ : ∀ i, (J.X i).IsFlasque) :
    QuasiIso (((pushforward Ab U.inclusion').mapHomologicalComplex (.up ℤ)).map f) := by
  apply Sheaf.CohomologyStalkIs.TopCat.quasiIso_of_cofinal_section_quasiIso X
  intro x V hx
  refine ⟨V, le_rfl, hx, ?_⟩
  let Y := TopCat.of U
  let W : Opens Y := (Opens.map U.inclusion').obj V
  let R := W.isOpenEmbedding.sheafPullback Ab
  let : R.Additive := Sheaf.OpenRestriction.TopCat.openSheafRestriction_additive Y W
  let RF := R.mapHomologicalComplex (.up ℤ)
  let g := RF.map f
  let : QuasiIso g := Sheaf.OpenRestriction.TopCat.openSheafRestriction_map_quasiIso Y W f
  let : CochainComplex.IsStrictlyGE (RF.obj I) a := inferInstance
  let : CochainComplex.IsStrictlyGE (RF.obj J) b := inferInstance
  let : (global (TopCat.of W)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have h : QuasiIso (((global (TopCat.of W)).mapHomologicalComplex (.up ℤ)).map g) :=
    Sheaf.FlasqueQuasiIso.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsComplex_map_quasiIso
      g a b (fun i => by
        let := hI i
        exact Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque Y W (I.X i))
      (fun i => by
        let := hJ i
        exact Sheaf.OpenRestriction.TopCat.openSheafRestriction_isFlasque Y W (J.X i))
  let E := DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation Y W
  let G := global (TopCat.of W)
  let : (R ⋙ G).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let : (DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation Y W).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  have hTop : W.isOpenEmbedding.functor.obj ⊤ = W := by
    ext y
    simp
  let e : R ⋙ G ≅ E :=
    Functor.isoWhiskerLeft (sheafToPresheaf (Opens.grothendieckTopology Y) Ab)
      ((evaluation (Opens Y)ᵒᵖ Ab).mapIso (eqToIso (congrArg op hTop)))
  let t := NatIso.mapHomologicalComplex e (.up ℤ)
  let : IsIso (t.hom.app I) := (t.app I).isIso_hom
  let : IsIso (t.hom.app J) := (t.app J).isIso_hom
  let := h
  have hnat := t.hom.naturality f
  change (((global (TopCat.of W)).mapHomologicalComplex (.up ℤ)).map g) ≫ t.hom.app J =
    t.hom.app I ≫ ((E.mapHomologicalComplex (.up ℤ)).map f) at hnat
  have : QuasiIso (t.hom.app I ≫ ((E.mapHomologicalComplex (.up ℤ)).map f)) := by rw [← hnat]; infer_instance
  exact quasiIso_of_comp_left (t.hom.app I) ((E.mapHomologicalComplex (.up ℤ)).map f)

/-- The supported terms of the ambient injective resolution are calculated by actual
relative singular cohomology, sheafified on the ambient space. -/
def injectiveSupportCohomologySheafIsoRelative (X : TopCat.{0}) [T2Space X]
    [∀ V : Opens X, ParacompactSpace V]
    (hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ (W : Opens X), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (S : Set X) (hS : IsClosed S) (n : ℕ) :=
  let U : Opens X := ⟨Sᶜ, hS.isOpen_compl⟩
  let f := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex X hX U
  let hf : QuasiIso f := SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex_quasiIso X hX U
  let hi : IsIso (HomologicalComplex.homologyMap f (n : ℤ)) :=
    (quasiIsoAt_iff_isIso_homologyMap f (n : ℤ)).mp (hf.quasiIsoAt (n : ℤ))
  (@asIso _ _ _ _ (HomologicalComplex.homologyMap f (n : ℤ)) hi).symm ≪≫
    SingularCohomologySheafComparison.Singular.supportedSingularCohomologySheafIsoRelative X S hS n

private abbrev qAb := AddCommGrpCat.of ℚ
private abbrev inj (X : TopCat.{0}) := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X qAb
private abbrev extendNat := ComplexShape.embeddingUpNat
private abbrev addOpenPushforward {X : TopCat.{0}} (U : Opens X) := pushforward Ab U.inclusion'
private theorem addOpenPushforward_additive {X : TopCat.{0}} (U : Opens X) : (addOpenPushforward U).Additive where
  map_add := by intros; rfl
private abbrev restrictedResolution (X : TopCat.{0}) (U : Opens X) :=
  OpenInjectiveTo.TopCat.restrictedAmbientConstantResolution X U qAb

/-- The open direct image of the ambient restricted resolution compares to the
open direct image of its own injective resolution by a quasi-isomorphism. -/
def openInjectiveDirectImageComparison (X : TopCat.{0}) (U : Opens X) :=
  let K := restrictedResolution X U
  let p := addOpenPushforward U
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U qAb
  let e := @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    _ _ _ _ _ _ _ _ p (addOpenPushforward_additive U) _ _ _ _ K extendNat
  e.inv ≫ (p.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.extendMap b extendNat)

instance openInjectiveDirectImageComparison_quasiIso (X : TopCat.{0}) (U : Opens X) :
    QuasiIso (openInjectiveDirectImageComparison X U) := by
  let K := restrictedResolution X U
  let L := (inj (TopCat.of U)).cocomplex
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U qAb
  let : QuasiIso b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution_quasiIso X U qAb
  let c := HomologicalComplex.extendMap b extendNat
  let : QuasiIso c := (HomologicalComplex.quasiIso_extendMap_iff b extendNat).mpr inferInstance
  have hK := FlasqueExtendNat.TopCat.extendNat_term_isFlasque K
    (OpenInjectiveTo.TopCat.restrictedAmbientConstantResolution_isFlasque X U qAb)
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
      (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X).X n
  let a := (DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward X U).app F
  let : F.IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X F
  change (ShortComplex.mk (kernel.ι a) a (kernel.condition a)).ShortExact
  exact ⟨ShortComplex.kernelSequence_exact a⟩

private abbrev ambientResolution (X : TopCat.{0}) :=
  SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X

private abbrev restrictionFunctor (X : TopCat.{0}) (U : Opens X) :=
  DerivedSections.TopCat.Sheaf.openRestrictionPushforward X U

private theorem restrictionFunctorAdditive (X : TopCat.{0}) (U : Opens X) :
    (restrictionFunctor X U).Additive where
  map_add := by intros; rfl

private abbrev restrictionSequence (X : TopCat.{0}) (U : Opens X) :=
  DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionComplexShortComplex X U (ambientResolution X)

private abbrev openResolutionExtendIso (X : TopCat.{0}) (U : Opens X) :=
  @OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso _ _ _ _ _ _ _ _
    (addOpenPushforward U) (addOpenPushforward_additive U) _ _ _ _ (inj (TopCat.of U)).cocomplex extendNat

/-- The natural augmentation from the rational constant sheaf concentrated in degree zero,
represented here by extension from the nonnegative complex. -/
abbrev constantAugmentation (X : TopCat.{0}) := HomologicalComplex.extendMap (inj X).ι extendNat

/-- Map the degreewise open restriction of the ambient injective resolution to
the direct image of the independently chosen open injective resolution. -/
def ambientRestrictionDirectImageComparison (X : TopCat.{0}) (U : Opens X) :=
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
        ((CochainComplex.single₀ _).map (SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' qAb) ≫
          (HomologicalComplex.singleMapHomologicalComplex (addOpenPushforward U) (.up ℕ) 0).inv.app _ ≫
          ((addOpenPushforward U).mapHomologicalComplex (.up ℕ)).map (inj (TopCat.of U)).ι)
        extendNat ≫ (openResolutionExtendIso X U).inv := by
  let K := (inj X).cocomplex
  let F := restrictionFunctor X U
  let a := OpenInjectiveTo.TopCat.ambientInjectiveRestriction X U qAb
  let b := OpenInjectiveTo.TopCat.restrictedAmbientToOpenResolution X U qAb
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
    OpenInjectiveTo.TopCat.ambientToOpenInjectiveResolution X U qAb) extendNat ≫ _ = _
  rw [OpenInjectiveTo.TopCat.ambientAugmentation_comp_openResolution]

local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

private abbrev plusQ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)

private abbrev openTop (X : TopCat.{0}) (U : Opens X) := (Opens.toTopCat X).obj U

private abbrev plusConstant (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨((CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology X) Ab).obj qAb)).extend extendNat,
    ⟨0, inferInstance⟩⟩

private abbrev plusInjective (X : TopCat.{0}) : CochainComplex.Plus (ASh X) :=
  ⟨ambientResolution X, ⟨0, inferInstance⟩⟩

private abbrev plusAugmentation (X : TopCat.{0}) : plusConstant X ⟶ plusInjective X := ⟨constantAugmentation X⟩

private instance plusAugmentation_isIso (X : TopCat.{0}) : IsIso ((plusQ X).map (plusAugmentation X)) :=
  Localization.inverts (plusQ X) (CochainComplex.Plus.quasiIso _) (plusAugmentation X)
    ((HomologicalComplex.quasiIso_extendMap_iff (inj X).ι extendNat).mpr (inj X).quasiIso)

abbrev additiveConstantInDerived (X : TopCat.{0}) := (plusQ X).obj (plusConstant X)

private abbrev restrictionNat (X : TopCat.{0}) (U : Opens X) :=
  (CochainComplex.single₀ _).map (SheafCohomology.TopCat.Sheaf.constantRestriction U.inclusion' qAb) ≫
    (HomologicalComplex.singleMapHomologicalComplex (addOpenPushforward U) (.up ℕ) 0).inv.app _

private def additiveRestrictionOnComplex (X : TopCat.{0}) (U : Opens X)
    (P : (addOpenPushforward U).Additive) :
    plusConstant X ⟶ ((addOpenPushforward U).mapCochainComplexPlus).obj (plusConstant (openTop X U)) :=
  ⟨HomologicalComplex.extendMap (restrictionNat X U) extendNat ≫
    (@OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
      _ _ _ _ _ _ _ _ (addOpenPushforward U) P _ _ _ _
      ((CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology (openTop X U)) Ab).obj qAb)) extendNat).inv⟩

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
  let D := (CochainComplex.single₀ _).obj ((constantSheaf (Opens.grothendieckTopology (openTop X U)) Ab).obj qAb)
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
    let : ∀ n, Injective (I.obj.X n) := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_injective (openTop X U)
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

private abbrev addConstSheaf (X : TopCat.{0}) :=
  (constantSheaf (Opens.grothendieckTopology X) Ab).obj qAb

/-- The extended constant complex is concentrated in degree zero. -/
def additiveConstantInDerivedSingleIso (X : TopCat.{0}) :
    additiveConstantInDerived X ≅ (DerivedCategory.Plus.singleFunctor (ASh X) 0).obj (addConstSheaf X) := by
  let K : CochainComplex.Plus (ASh X) :=
    ⟨(CochainComplex.singleFunctor (ASh X) 0).obj (addConstSheaf X), ⟨0, inferInstance⟩⟩
  let i := CochainComplex.Plus.ι (ASh X)
  let e : i.obj (plusConstant X) ≅ i.obj K := HomologicalComplex.extendSingleIso extendNat (addConstSheaf X) 0 0 rfl
  exact (plusQ X).mapIso ((CochainComplex.Plus.fullyFaithfulι (ASh X)).preimageIso e)

private theorem ambientInjectiveHigherCohomologyIsZero (X : TopCat.{0}) (n : ℤ) (hn : 0 < n) :
    IsZero ((ambientResolution X).homology n) := by
  let H := DerivedCategory.Plus.homologyFunctor (ASh X) n
  let r := asIso ((plusQ X).map (plusAugmentation X))
  let K := (DerivedCategory.Plus.singleFunctor (ASh X) 0).obj (addConstSheaf X)
  let e := (DerivedCategory.homologyFunctorFactors _ n).symm.app (ambientResolution X) ≪≫
    H.mapIso (r.symm ≪≫ additiveConstantInDerivedSingleIso X)
  have hK : K.IsLE 0 := inferInstance
  exact e.isZero_iff.mpr (DerivedCategory.Plus.isZero_homology_of_isLE K 0 n hn)

/-- In support degrees at least two, the connecting isomorphism identifies the
actual supported injective cohomology sheaf with the preceding open direct image. -/
def additiveDirectImageToInjectiveSupportIso (X : TopCat.{0}) (U : Opens X) (n : ℤ) (hn : 1 < n) :
    (DerivedCategory.Plus.homologyFunctor (ASh X) (n - 1)).obj
      ((addOpenPushforward U).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ASh (openTop X U)) 0).obj (addConstSheaf (openTop X U)))) ≅
      (restrictionSequence X U).X₁.homology n := by
  let H := DerivedCategory.Plus.homologyFunctor (ASh X) (n - 1)
  let p := (addOpenPushforward U).rightDerivedFunctorPlus
  let e := additiveDirectImageResolutionIso X U
  have hRel : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  let S := restrictionSequence X U
  let hS := supportedInjectiveResolutionShortExact X U
  exact H.mapIso ((p.mapIso (additiveConstantInDerivedSingleIso (openTop X U))).symm ≪≫ e.symm) ≪≫
    (DerivedCategory.homologyFunctorFactors (ASh X) (n - 1)).app S.X₃ ≪≫
    hS.δIso (n - 1) n hRel (ambientInjectiveHigherCohomologyIsZero X (n - 1) (by omega))
      (ambientInjectiveHigherCohomologyIsZero X n (by omega))

end

end MumfordUpstream.LocalSupportInjective
