import MumfordUpstream.NativeLocalSupportComparison
import MumfordUpstream.RelativeCohomologyComparison
import OAI.AlgebraicGeometry.DivisorClass.Chern.ThomOrientationSheaf
import OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SheafPurity

/-! # Comparing the geometric Thom cohomology sheaf to native support -/

namespace MumfordUpstream.NativeThomLeray

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.RationalCoefficientSheaves Mumford.CurveConstantExtension
open MumfordUpstream.NativeLocalSupportComparison MumfordUpstream.RelativeCohomologyComparison
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Support.RelativeCohomologySheaf.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.DivisorClass.Chern.ThomOrientationSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : Coeff ⥤ Ab := forget₂ _ _
private abbrev UZ : ModuleCat.{0} ℤ ⥤ Ab := forget₂ _ _

local instance : UQ.IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom ℚ)).comp UZ.asEquivalence.toAdjunction).isLeftAdjoint

local instance : UQ.IsRightAdjoint :=
  (UZ.asEquivalence.symm.toAdjunction.comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ))).isRightAdjoint

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private def sheafifySectionsCohomologyIso (X : TopCat.{0})
    (K : CochainComplex (RationalSheaves X) ℕ) (n : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology X) Coeff).obj (SheafSections.sheafSectionCohomologyPresheaf K n) ≅
      K.homology n := by
  let J := Opens.grothendieckTopology X
  let F := presheafToSheaf J Coeff
  let : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (presheafToSheaf J Coeff))
  let : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (presheafToSheaf J Coeff))
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let : (sheafToPresheaf J Coeff).Additive := Functor.additive_of_preserves_binary_products _
  let L := SheafSections.sheafUnderlyingCochainComplex K
  let e := @asIso _ _ _ _ (sheafificationAdjunction J Coeff).counit (sheafification_reflective (J := J) (D := Coeff))
  let G := HomologicalComplex.homologyFunctor (RationalSheaves X) (.up ℕ) n
  let E := (NatIso.mapHomologicalComplex e (.up ℕ)).app K
  exact F.mapIso (Stalk.openCohomologyPresheafIso L n) ≪≫ ((L.sc n).mapHomologyIso F).symm ≪≫ G.mapIso E

private abbrev supported (X : TopCat.{0}) (U : Opens X) :=
  Cohomology.supportedSingularSheafComplex Q X U

/-- The supported singular complex used by the pinned geometric Thom
construction and the relative Betti sheaf are compared on the actual site. -/
def geometricSupportedCohomologyIsoRelative (X : TopCat.{0}) [MetrizableSpace X]
    (S : Set X) (hS : IsClosed S) (n : ℕ) :
    (rationalSheafForget X).obj ((supported X ⟨Sᶜ, hS.isOpen_compl⟩).homology n) ≅
      supportRelativeCohomologySheaf X S n := by
  let U : Opens X := ⟨Sᶜ, hS.isOpen_compl⟩
  let J := Opens.grothendieckTopology X
  let P := RelativeOpenSupport.relativeCohomologyPresheaf Q X Sᶜ n
  let e := (sheafComposeNatIso J UQ (sheafificationAdjunction J Coeff) (sheafificationAdjunction J Ab)).app P
  let q := RelativeSupportedNaturality.relativeSupportedCohomologyPresheafIso ℚ X U n
  let t := (presheafToSheaf J Coeff).mapIso q ≪≫ sheafifySectionsCohomologyIso X (supported X U) n
  exact (rationalSheafForget X).mapIso t.symm ≪≫ e.symm ≪≫
    (presheafToSheaf J Ab).mapIso (supportRelativePresheafIso X S n)

private def thomCoefficientConstantIso (E : TopCat.{0}) :
    constantRationalSheaf E ≅
      OAI.AlgebraicGeometry.DivisorClass.Chern.Rational.ConstantSheaf.RationalCech.locallyConstantRationalSheaf E := by
  let C := OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q E
  let D := OAI.AlgebraicGeometry.DivisorClass.Chern.Rational.ConstantSheaf.RationalCech.locallyConstantRationalSheaf E
  let e : C ≅ D := {
    hom := ⟨{ app := fun _ => 𝟙 _, naturality := by intro V W f; apply ModuleCat.hom_ext; rfl }⟩
    inv := ⟨{ app := fun _ => 𝟙 _, naturality := by intro V W f; apply ModuleCat.hom_ext; rfl }⟩
    hom_inv_id := by apply Sheaf.hom_ext; ext V x; rfl
    inv_hom_id := by apply Sheaf.hom_ext; ext V x; rfl }
  exact Mumford.ConstantModuleAcyclic.constantModuleIso E Q ≪≫ e

variable {A : OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety} {p : ℕ}

private theorem geometricThomPurity (Z : DimensionCycles.DimensionCycleSupport A p) (n : ℕ) (hn : n ≠ 2 * p) :
    IsZero (Z.regularThomSheafComplex.homology n) := by
  apply GlobalSupportPurity.Cycles.rationalSheafComplex_homology_isZero_of_stalk
  intro x
  by_cases hx : x ∈ Set.range Z.regularComplementInclusion
  · obtain ⟨z, rfl⟩ := hx
    apply (Z.regularFixedNormalPair z).supportedStalk_homology_isZero Z.regularThomComplementOpen rfl n
    simpa only [Module.finrank_fin_fun] using hn
  · exact Cycles.supportedSingularSheaf_stalk_homology_isZero_of_mem
      (X := TopCat.of Z.regularAmbientSpace) Q Z.regularThomComplementOpen x hx n

private abbrev thomOpenInclusion (Z : DimensionCycles.DimensionCycleSupport A p) :=
  @Opens.inclusion' (TopCat.of Z.regularAmbientSpace) Z.regularThomComplementOpen

/-- The actual regular-locus Thom theorem from the pinned geometric cycle
library gives the shifted constant native support complex. -/
def geometricNativeDerivedOrientation (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p)
    (hX : ∀ (x : Z.regularAmbientSpace) (V : Opens Z.regularAmbientSpace), x ∈ V →
      ∃ W : Opens Z.regularAmbientSpace, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V)
    (hconn : HasConnectedPreimageBasis (thomOpenInclusion Z)) :
    ((derivedRationalPushforward Z.regularComplementTopCatMap).obj
      (constantRationalComplex (TopCat.of Z.regularAnalyticSpace)))⟦-((2 * p : ℕ) : ℤ)⟧ ≅
      rationalSupportSheafComplex (thomOpenInclusion Z) := by
  let X := TopCat.of Z.regularAmbientSpace
  let E := TopCat.of Z.regularAnalyticSpace
  let i := Z.regularComplementTopCatMap
  let U := Z.regularThomComplementOpen
  let : MetrizableSpace X := Z.regularAmbientSpace_metrizable
  let : ∀ W : Opens X, ParacompactSpace W := fun W => by
    let : MetricSpace W := metrizableSpaceMetric W
    infer_instance
  have hi : Topology.IsClosedEmbedding i := Z.isClosedEmbedding_regularComplementInclusion
  let e (n : ℕ) : (rationalSheafForget X).obj (Z.regularThomSheafComplex.homology n) ≅
      supportRelativeCohomologySheaf X (Set.range i) n :=
    geometricSupportedCohomologyIsoRelative X (Set.range i) hi.isClosed_range n
  let g := (rationalSheafPushforward i).mapIso (thomCoefficientConstantIso E) ≪≫
    (regularThomOrientationSheafIso Z).symm
  let t := (TopCat.Sheaf.pushforward Ab i).mapIso (rationalSheafForgetConstantIso E).symm ≪≫
    ((rationalSheafForgetPushforwardIso i).app (constantRationalSheaf E)).symm ≪≫
    (rationalSheafForget X).mapIso g ≪≫ e (2 * p)
  exact nativeDerivedOrientationOfRelative hX i hi (2 * p) (by omega) U rfl hconn
    (fun n _ hn => (e n).isZero_iff.mp ((rationalSheafForget X).map_isZero (geometricThomPurity Z n hn))) t

#print axioms geometricSupportedCohomologyIsoRelative
#print axioms geometricNativeDerivedOrientation

end

end MumfordUpstream.NativeThomLeray
