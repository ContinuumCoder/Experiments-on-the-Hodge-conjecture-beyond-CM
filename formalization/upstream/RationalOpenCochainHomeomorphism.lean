import MumfordUpstream.RationalInjectiveHomeomorphism
import MumfordUpstream.RationalSingularAugmentationPullback
import MumfordUpstream.ResolutionComparisonHomotopy

/-! The actual comparison from open singular cochains to an ambient
injective resolution is natural under transport by homeomorphisms. -/

namespace MumfordUpstream.RationalOpenCochainHomeomorphism

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveConstantExtension Mumford.ConstantModuleAcyclic Mumford.RationalOpenCochainComparison
open MumfordUpstream.RationalSingularAugmentationPullback MumfordUpstream.SingularSheafPullback
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.RationalInjectiveHomeomorphism
open MumfordUpstream.ResolutionComparisonHomotopy
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ModuleCat.{0} ℚ
private abbrev P {X Y : TopCat.{0}} (e : X ⟶ Y) := rationalSheafPushforward e
private abbrev A := constantRationalSheaf

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := rfl

theorem constantQIso_eq_constantModuleIso (X : TopCat.{0}) : constantQIso X = constantModuleIso X Q := by
  let L := OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q X
  apply Iso.ext
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _ L.property
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro a
  exact (constantQIso_hom_toSheafify X V.unop a).trans (constantModuleIso_hom_toSheafify X Q V.unop a).symm

theorem openCochainResolution_augmentation_eq {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] : (openCochainSingularResolution X).augmentation =
      (constantModuleIso X Q).hom ≫ rationalSingularAugmentation X := by
  rw [openCochainSingularResolution_augmentation, constantQIso_eq_constantModuleIso]
  rfl

private theorem openCochainAugmentation_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] :
    (openCochainSingularResolution Y).augmentation ≫ (singularSheafComplexPullback Q f).f 0 =
      rationalConstantSheafMap f ≫ (P f).map (openCochainSingularResolution X).augmentation := by
  have h : rationalConstantSheafMap f = constantSheafRestriction f := rfl
  rw [h, openCochainResolution_augmentation_eq, openCochainResolution_augmentation_eq]
  change ((constantModuleIso Y Q).hom ≫ rationalSingularAugmentation Y) ≫ singularSheafDegreePullback Q f 0 = _
  simp only [Category.assoc]
  rw [rationalSingularAugmentation_pullback]
  simp only [Functor.map_comp, ← Category.assoc]
  rw [constantSheafRestriction_compare]

private abbrev S {X : TopCat.{0}} (U : Opens X) := (rationalSheafSections U).mapHomologicalComplex (.up ℕ)

local instance {X : TopCat.{0}} (U : Opens X) : (rationalSheafSections U).Additive where
  map_add := rfl

variable {X Y : TopCat.{0}} (e : X ≅ Y)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y]
  (I : InjectiveResolution (A X)) (J : InjectiveResolution (A Y))

/-- The induced resolution morphism over the same target, with the
usual constant-sheaf restriction as its augmentation. -/
abbrev openResolutionPullback := InjectiveResolution.desc (rationalConstantSheafMap e.hom)
  (pushforwardInjectiveResolution e I) J

private def openResolutionPullback_homotopy :
    Homotopy (singularSheafComplexPullback Q e.hom ≫ ((P e.hom).mapHomologicalComplex (.up ℕ)).map
      (toInjective (openCochainSingularResolution X) I))
      (toInjective (openCochainSingularResolution Y) J ≫ openResolutionPullback e I J) := by
  let K := openCochainSingularResolution Y
  let L := openCochainSingularResolution X
  let f := P e.hom
  let I' := pushforwardInjectiveResolution e I
  let s := singularSheafComplexPullback Q e.hom
  let u := rationalConstantSheafMap e.hom
  apply comparisonHomotopy (K := K) (J := I')
  change K.augmentation ≫ s.f 0 ≫ f.map ((toInjective L I).f 0) =
    K.augmentation ≫ (toInjective K J).f 0 ≫ (openResolutionPullback e I J).f 0
  have hX : (openCochainSingularResolution X).augmentation ≫ (toInjective L I).f 0 = I.ι.f 0 :=
    augmentation_zeroMap L I
  have hY : K.augmentation ≫ (toInjective K J).f 0 = J.ι.f 0 := augmentation_zeroMap K J
  rw [← Category.assoc, openCochainAugmentation_pullback, Category.assoc, ← Functor.map_comp, hX,
    ← Category.assoc, hY, InjectiveResolution.desc_commutes_zero, pushforwardInjectiveResolution_aug_zero]

/-- In degree `n`, the same native injective comparison used on the
regular open intertwines literal singular pullback with resolution
pullback. -/
theorem openToInjective_homeomorphism (V : Opens Y) (n : ℕ) :
    Functor.singularCohomologyPullback Q (inverseImageOpenMap e.hom V) n ≫
      homologyMap (openToInjective I ((Opens.map e.hom).obj V)) n =
    homologyMap (openToInjective J V) n ≫ homologyMap ((S V).map (openResolutionPullback e I J)) n := by
  let f := e.hom
  let U := (Opens.map f).obj V
  let R := singularCochainsToOpenSheafSections Q Y V
  let L := singularCochainsToOpenSheafSections Q X U
  let p := Functor.singularPullback Q (inverseImageOpenMap f V)
  let j := toInjective (openCochainSingularResolution Y) J
  let i := toInjective (openCochainSingularResolution X) I
  let g := singularSheafComplexPullback Q f
  let d := openResolutionPullback e I J
  have h := ((rationalSheafSections V).mapHomotopy (openResolutionPullback_homotopy e I J)).homologyMap_eq n
  have hC := (singularSheafSectionsPullback_unit Q f V).symm
  change p ≫ L = R ≫ (S V).map g at hC
  rw [openToInjective_from_augmented, openToInjective_from_augmented, homologyMap_comp, homologyMap_comp]
  change homologyMap p n ≫ (homologyMap L n ≫ homologyMap ((S U).map i) n) =
    (homologyMap R n ≫ homologyMap ((S V).map j) n) ≫ homologyMap ((S V).map d) n
  rw [← Category.assoc, ← homologyMap_comp, hC, homologyMap_comp, Category.assoc, Category.assoc]
  change homologyMap R n ≫ (homologyMap ((S V).map g) n ≫
      homologyMap ((S V).map (((P f).mapHomologicalComplex (.up ℕ)).map i)) n) = _
  calc
    _ = homologyMap R n ≫ homologyMap ((S V).map (g ≫ ((P f).mapHomologicalComplex (.up ℕ)).map i)) n := by
      rw [(S V).map_comp, homologyMap_comp]
    _ = homologyMap R n ≫ homologyMap ((S V).map (j ≫ d)) n := congrArg (homologyMap R n ≫ ·) h
    _ = _ := by rw [(S V).map_comp, homologyMap_comp]

#print axioms openToInjective_homeomorphism

end
end MumfordUpstream.RationalOpenCochainHomeomorphism
