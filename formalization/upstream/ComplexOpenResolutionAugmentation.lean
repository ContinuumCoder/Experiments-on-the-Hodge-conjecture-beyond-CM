import MumfordUpstream.ComplexLocalizationOpenReadout
import MumfordUpstream.ComplexSingularAugmentationOpen
import MumfordUpstream.AbsoluteSingularCoefficientReadout

/-! The ambient and open injective resolutions of the complex constant
sheaf give the same comparison after taking sections on the open. -/

namespace MumfordUpstream.ComplexOpenSingularBetti

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open MumfordUpstream.ComplexSingularAugmentationOpen MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.SingularSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev z := ComplexShape.up ℕ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev F (X : TopCat.{0}) := (sheafForget X).mapHomologicalComplex z
private abbrev k := complexSingularAbsoluteNatComplex
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := complexSupportPushforward f
private abbrev E (X : TopCat.{0}) (U : Opens X) := supportEvaluation X U
private abbrev D := complexSupportConstant

local instance complexOpenDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance complexOpenPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := complexSupportPushforward_additive f
local instance complexOpenEAdd (X : TopCat.{0}) (U : Opens X) : (E X U).Additive := ⟨by intros; rfl⟩

private abbrev U₀ {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev R (X : TopCat.{0}) (U : Opens X) := openRestrictionPushforward X U
local instance complexOpenRAdd (X : TopCat.{0}) (U : Opens X) : (R X U).Additive := ⟨by intros; rfl⟩
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev one := complexSingularConstantComplex

private abbrev j (X : TopCat.{0}) := complexConstantInjectiveComplex X

def complexSingularPullbackNat {X Y : TopCat.{0}} (f : X ⟶ Y) :
    k Y ⟶ ((P f).mapHomologicalComplex z).obj (k X) :=
  (F Y).map (singularSheafComplexPullback C f)

private abbrev restrictionNat {X Y : TopCat.{0}} (f : X ⟶ Y) := complexConstantRestrictionNat f

theorem singularPullbackNat_augments {X Y : TopCat.{0}} (f : X ⟶ Y) :
    complexSingularAugmentationNat Y ≫ complexSingularPullbackNat f =
      restrictionNat f ≫ ((P f).mapHomologicalComplex z).map (complexSingularAugmentationNat X) := by
  apply (CochainComplex.fromSingle₀Equiv _ (D Y)).injective
  apply Subtype.ext
  change (complexSingularAugmentationNat Y ≫ complexSingularPullbackNat f).f 0 =
    (restrictionNat f ≫ ((P f).mapHomologicalComplex z).map (complexSingularAugmentationNat X)).f 0
  simp only [restrictionNat,complexConstantRestrictionNat,HomologicalComplex.comp_f,CochainComplex.single₀_map_f_zero,
    singleMapHomologicalComplex_inv_app_self,CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv,
    Category.id_comp,Functor.mapHomologicalComplex_map_f]
  exact complexSingularAugmentationNat_f_zero_pullback f

private abbrev aug := complexSingularAugmentation

theorem complexSingularAugmentation_isIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    IsIso ((Q X).map (aug X)) := by
  let a := (aug X).hom
  let b := complexSingularToInjective X
  let i := OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)
  let : QuasiIso b := inferInstanceAs (QuasiIso (complexSingularToInjective X))
  have h : a ≫ b = constantAugmentation X := complexSingularToInjective_augments X
  have h₀ : QuasiIso (constantAugmentation X) :=
    (HomologicalComplex.quasiIso_extendMap_iff i.ι e).mpr i.quasiIso
  let : QuasiIso (a ≫ b) := h ▸ h₀
  have ha : QuasiIso a := quasiIso_of_comp_right a b
  exact Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) (aug X) ha

private abbrev pushedExtensionIso {X Y : TopCat.{0}} (f : X ⟶ Y) (K : CochainComplex (A X) ℕ) :=
  complexSupportPushedExtension f K

/-- The direct-image map induced by singular restriction and the
independent injective resolution on the open. -/
def singularToIndependentOpen (X : TopCat.{0}) (U : Opens X)
    [StronglyLocallyContractibleSpace (U₀ U)] :
    (complexSingularAbsoluteComplex X).obj ⟶ ((P U.inclusion').mapHomologicalComplex (.up ℤ)).obj (j (U₀ U)) :=
  let f := U.inclusion'
  extendMap (complexSingularPullbackNat f) e ≫ (pushedExtensionIso f (k (U₀ U))).inv ≫
    ((P f).mapHomologicalComplex (.up ℤ)).map (complexSingularToInjective (U₀ U))

abbrev complexAmbientInjectiveRestriction (X : TopCat.{0}) (U : Opens X) :=
  complexAmbientRestriction X U

private theorem augmentedExtensionToImage
    {A B : Type u} [Category A] [Category B] [Abelian A] [Abelian B]
    (F₀ : A ⥤ B) [F₀.Additive] {J K : CochainComplex A ℕ} {L M : CochainComplex B ℕ}
    {I : CochainComplex A ℤ} (a : J ⟶ K) (a₀ : L ⟶ M)
    (g : M ⟶ ((F₀.mapHomologicalComplex z).obj K))
    (v : L ⟶ ((F₀.mapHomologicalComplex z).obj J))
    (t : K.extend e ⟶ I) (c : J.extend e ⟶ I)
    (h₀ : a₀ ≫ g = v ≫ (F₀.mapHomologicalComplex z).map a)
    (h₁ : extendMap a e ≫ t = c) :
    extendMap a₀ e ≫ extendMap g e ≫
      (mapExtendCanonicalIso F₀ K e).inv ≫ (F₀.mapHomologicalComplex (.up ℤ)).map t =
    extendMap v e ≫ (mapExtendCanonicalIso F₀ J e).inv ≫ (F₀.mapHomologicalComplex (.up ℤ)).map c := by
  let S := F₀.mapHomologicalComplex (.up ℤ)
  let S₀ := F₀.mapHomologicalComplex z
  let p := (mapExtendCanonicalIso F₀ J e).inv
  let q := (mapExtendCanonicalIso F₀ K e).inv
  let m := extendMap (S₀.map a) e
  have hm : m ≫ q = p ≫ S.map (extendMap a e) :=
    OAI.Algebra.Homology.MapExtendNaturality.HomologicalComplex.mapExtendCanonicalIso_inv_naturality F₀ a e
  have hn : extendMap a₀ e ≫ extendMap g e = extendMap v e ≫ m :=
    (extendMap_comp a₀ g e).symm.trans
      ((congrArg (fun u => extendMap u e) h₀).trans (extendMap_comp v (S₀.map a) e))
  rw [← Category.assoc (extendMap a₀ e),hn,Category.assoc,reassoc_of% hm,← S.map_comp,h₁]

private theorem singularToIndependentOpen_augments (X : TopCat.{0}) (U : Opens X)
    [StronglyLocallyContractibleSpace (U₀ U)] :
    (aug X).hom ≫ singularToIndependentOpen X U =
      extendMap (restrictionNat U.inclusion') e ≫
        (pushedExtensionIso U.inclusion' ((CochainComplex.single₀ _).obj (D (U₀ U)))).inv ≫
        ((P U.inclusion').mapHomologicalComplex (.up ℤ)).map (constantAugmentation (U₀ U)) := by
  let f := U.inclusion'
  have h₀ := singularPullbackNat_augments f
  have h₁ := complexSingularToInjective_augments (U₀ U)
  exact @augmentedExtensionToImage (A (U₀ U)) (A X) _ _ _ _ (P f) (complexOpenPAdd f)
    ((CochainComplex.single₀ _).obj (D (U₀ U))) (k (U₀ U))
    ((CochainComplex.single₀ _).obj (D X)) (k X) (j (U₀ U))
    (complexSingularAugmentationNat (U₀ U)) (complexSingularAugmentationNat X)
    (complexSingularPullbackNat f) (restrictionNat f)
    (complexSingularToInjective (U₀ U)) (constantAugmentation (U₀ U)) h₀ h₁

def ambientToOpenPlus (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] (U : Opens X) :
    complexSingularAbsoluteComplex X ⟶ directImageOpenInjectiveComplex X U := by
  let K := (complexSingularAbsoluteComplex X).obj
  let L := (directImageOpenInjectiveComplex X U).obj
  let f : K ⟶ j X := complexSingularToInjective X
  let g := complexAmbientInjectiveRestriction X U
  let h : _ ⟶ L := ambientRestrictionDirectImageComparison X U
  exact ⟨f ≫ g ≫ h⟩

def intrinsicToOpenPlus (X : TopCat.{0}) (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] :
    complexSingularAbsoluteComplex X ⟶ directImageOpenInjectiveComplex X U :=
  ⟨singularToIndependentOpen X U⟩

theorem ambientToOpenPlus_hom (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] (U : Opens X) :
    (ambientToOpenPlus X U).hom =
      complexSingularToInjective X ≫ complexAmbientInjectiveRestriction X U ≫
        ambientRestrictionDirectImageComparison X U := rfl

theorem intrinsicToOpenPlus_hom (X : TopCat.{0}) (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] :
    (intrinsicToOpenPlus X U).hom = singularToIndependentOpen X U := rfl

#print axioms singularToIndependentOpen_augments

theorem independentOpenComparison_augments (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] :
    (aug X).hom ≫ (complexSingularToInjective X ≫ complexAmbientInjectiveRestriction X U ≫
      ambientRestrictionDirectImageComparison X U) =
    (aug X).hom ≫ singularToIndependentOpen X U := by
  let a := (aug X).hom
  let t := complexSingularToInjective X
  let v := complexAmbientInjectiveRestriction X U ≫ ambientRestrictionDirectImageComparison X U
  have ht : a ≫ t = constantAugmentation X := complexSingularToInjective_augments X
  have hg := singularToIndependentOpen_augments X U
  have hb := ambientRestrictionDirectImageComparison_normalized_factor X U
  have hc := hb.trans hg.symm
  exact (Category.assoc a t v).symm.trans
    ((congrArg (· ≫ v) ht).trans hc)

#print axioms independentOpenComparison_augments

end
end MumfordUpstream.ComplexOpenSingularBetti
