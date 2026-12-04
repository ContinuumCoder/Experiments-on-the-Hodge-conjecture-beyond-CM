import MumfordUpstream.TermwiseInjectiveResolutionMaps
import MumfordUpstream.RationalOpenCochainHomeomorphism
import Mumford.CurveDerivedPushforward

/-! Functoriality of the actual rational Betti cochain comparison
under maps of open inverse images. The pushed injective complex may have
positive-degree cohomology. -/

namespace MumfordUpstream.RationalOpenCochainPullback

open CategoryTheory Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.RationalOpenCochainComparison
open Mumford.CurveConstantExtension Mumford.ConstantModuleAcyclic
open MumfordUpstream.RationalSingularAugmentationPullback MumfordUpstream.SingularSheafPullback
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.RationalOpenCochainHomeomorphism
open MumfordUpstream.TermwiseInjectiveResolutionMaps
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.OpenSheafComparison
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := rationalSheafPushforward f
private abbrev A := constantRationalSheaf

local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where map_add := rfl

private theorem augmentation_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] :
    (openCochainSingularResolution Y).augmentation ≫ (singularSheafComplexPullback Q f).f 0 =
      constantSheafRestriction f ≫ (P f).map (openCochainSingularResolution X).augmentation := by
  rw [openCochainResolution_augmentation_eq,openCochainResolution_augmentation_eq]
  change ((constantModuleIso Y Q).hom ≫ rationalSingularAugmentation Y) ≫
    singularSheafDegreePullback Q f 0 = _
  simp only [Category.assoc]
  rw [rationalSingularAugmentation_pullback]
  simp only [Functor.map_comp,← Category.assoc]
  rw [constantSheafRestriction_compare]

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  (I : InjectiveResolution (A X)) (J : InjectiveResolution (A Y))

private abbrev L := ((P f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private theorem pushedInjective (n : ℕ) : Injective ((L f I).X n) := by
  letI := rationalPushforward_preservesInjectives f
  letI := I.injective n
  change Injective ((P f).obj (I.cocomplex.X n))
  infer_instance

private theorem pullbackAugmentation_d :
    (constantSheafRestriction f ≫ (P f).map (I.ι.f 0)) ≫ (L f I).d 0 1 = 0 := by
  change (constantSheafRestriction f ≫ (P f).map (I.ι.f 0)) ≫ (P f).map (I.cocomplex.d 0 1) = 0
  rw [Category.assoc,← Functor.map_comp,I.ι_f_zero_comp_complex_d,Functor.map_zero,comp_zero]

/-- The map between actual injective cochain models relative to a
continuous map. Its augmentation is the ordinary constant-sheaf
restriction. -/
def injectiveCochainPullback : J.cocomplex ⟶ L f I :=
  extendAugmentation (ofInjective J) (L f I) (pushedInjective f I)
    (constantSheafRestriction f ≫ (P f).map (I.ι.f 0)) (pullbackAugmentation_d f I)

theorem injectiveCochainPullback_augmentation :
    J.ι.f 0 ≫ (injectiveCochainPullback f I J).f 0 =
      constantSheafRestriction f ≫ (P f).map (I.ι.f 0) :=
  extendAugmentation_comm (ofInjective J) (L f I) (pushedInjective f I) _ _

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y]

private def pullbackHomotopy :
    Homotopy (singularSheafComplexPullback Q f ≫ ((P f).mapHomologicalComplex (.up ℕ)).map
      (toInjective (openCochainSingularResolution X) I))
      (toInjective (openCochainSingularResolution Y) J ≫ injectiveCochainPullback f I J) := by
  let K := openCochainSingularResolution Y
  let L₀ := openCochainSingularResolution X
  let s := singularSheafComplexPullback Q f
  apply comparisonHomotopy K (L f I) (pushedInjective f I)
  change K.augmentation ≫ s.f 0 ≫ (P f).map ((toInjective L₀ I).f 0) =
    K.augmentation ≫ (toInjective K J).f 0 ≫ (injectiveCochainPullback f I J).f 0
  have hX : L₀.augmentation ≫ (toInjective L₀ I).f 0 = I.ι.f 0 := augmentation_zeroMap L₀ I
  have hY : K.augmentation ≫ (toInjective K J).f 0 = J.ι.f 0 := augmentation_zeroMap K J
  rw [← Category.assoc,augmentation_pullback,Category.assoc,← Functor.map_comp,hX,
    ← Category.assoc,hY,injectiveCochainPullback_augmentation]

private abbrev sec {X : TopCat.{0}} (U : Opens X) := (rationalSheafSections U).mapHomologicalComplex (.up ℕ)
local instance {X : TopCat.{0}} (U : Opens X) : (rationalSheafSections U).Additive where map_add := rfl

/-- On open inverse images the comparison induces literal singular
pullback, also for nonsurjective maps and open immersions. -/
theorem openToInjective_pullback (V : Opens Y) (n : ℕ) :
    Functor.singularCohomologyPullback Q (inverseImageOpenMap f V) n ≫
      homologyMap (openToInjective I ((Opens.map f).obj V)) n =
    homologyMap (openToInjective J V) n ≫
      homologyMap ((sec V).map (injectiveCochainPullback f I J)) n := by
  let U := (Opens.map f).obj V
  let R := singularCochainsToOpenSheafSections Q Y V
  let L := singularCochainsToOpenSheafSections Q X U
  let p := Functor.singularPullback Q (inverseImageOpenMap f V)
  let j := toInjective (openCochainSingularResolution Y) J
  let i := toInjective (openCochainSingularResolution X) I
  let g := singularSheafComplexPullback Q f
  let d := injectiveCochainPullback f I J
  have h := ((rationalSheafSections V).mapHomotopy (pullbackHomotopy f I J)).homologyMap_eq n
  have hC := (singularSheafSectionsPullback_unit Q f V).symm
  change p ≫ L = R ≫ (sec V).map g at hC
  rw [openToInjective_from_augmented,openToInjective_from_augmented,homologyMap_comp,homologyMap_comp]
  change homologyMap p n ≫ (homologyMap L n ≫ homologyMap ((sec U).map i) n) =
    (homologyMap R n ≫ homologyMap ((sec V).map j) n) ≫ homologyMap ((sec V).map d) n
  rw [← Category.assoc,← homologyMap_comp,hC,homologyMap_comp,Category.assoc,Category.assoc]
  change homologyMap R n ≫ (homologyMap ((sec V).map g) n ≫
    homologyMap ((sec V).map (((P f).mapHomologicalComplex (.up ℕ)).map i)) n) = _
  calc
    _ = homologyMap R n ≫ homologyMap ((sec V).map (g ≫ ((P f).mapHomologicalComplex (.up ℕ)).map i)) n := by
      rw [(sec V).map_comp,homologyMap_comp]
    _ = homologyMap R n ≫ homologyMap ((sec V).map (j ≫ d)) n := congrArg (homologyMap R n ≫ ·) h
    _ = _ := by rw [(sec V).map_comp,homologyMap_comp]

#print axioms openToInjective_pullback

end
end MumfordUpstream.RationalOpenCochainPullback
