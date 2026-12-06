import MumfordUpstream.CubicMovingRegularAmbientScheme
import MumfordUpstream.CubicResolvedIntersectionSelection
import MumfordUpstream.CubicWitnessCompactDimension
import MumfordUpstream.ClosedImmersionCompactThom
import OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion

/-! The complex-oriented Thom isomorphism of the actual regular
divisor of a moving compact cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAlgebraicFormsModel
open MumfordUpstream.CubicAlgebraicBaseProjection MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.CubicWitnessFiniteAffineAmbient MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.ClosedImmersionCompactThom
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.AffineDimension.Realization
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SourceSheaf.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SupportedThomSource.Constructions.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.OpenEmbeddingExtension.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C (q : CubicPlaneParameter) := coefficients q.rows q.2
private abbrev X (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (C q)
private abbrev Y (q : CubicPlaneParameter) := movingRegularAmbientOver q
private abbrev A := compactAmbientSchemeOver

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (C q) = range (movingSectionAmbientPoint q.rows q.2))
  [IsIntegral (X q).left]

private abbrev D := movingCubicRegularOver q hJ
private abbrev i := movingRegularDivisorInclusion q hJ

local instance movingRegularThomNonempty : Nonempty (D q hJ).left := movingCubicRegularOver_nonempty q hJ
local instance movingRegularAmbientThomNonempty : Nonempty (Y q).left := movingRegularAmbientOver_nonempty q
local instance movingThomAmbientIntegral : IsIntegral A.left := cubicAmbientScheme_isIntegral
local instance movingThomRegularAmbientIntegral : IsIntegral (Y q).left :=
  isIntegral_of_isOpenImmersion (movingRegularAmbientInclusion q).left
local instance movingThomRegularDivisorIntegral : IsIntegral (D q hJ).left :=
  isIntegral_of_isOpenImmersion (movingCubicRegularInclusion q hJ).left

omit [IsIntegral (X q).left] in
private theorem movingRegularAmbientDimension : TranscendenceDimension.schemeTranscendenceDimension (Y q).hom = 5 := by
  let j := movingRegularAmbientInclusion q
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left A.hom
  rw [Over.w j] at h
  rw [show A.hom = cubicAmbientToComplex from cubicAmbient_structure_eq.symm] at h
  exact h.trans witnessCompactAmbient_transcendenceDimension

private theorem movingRegularDivisorDimension : TranscendenceDimension.schemeTranscendenceDimension (D q hJ).hom = 4 := by
  let j := movingCubicRegularInclusion q hJ
  have hj := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left (X q).hom
  rw [Over.w j] at hj
  let : IsIntegral (cubicDivisorScheme (C q)) := inferInstanceAs (IsIntegral (X q).left)
  exact hj.trans (cubicDivisor_transcendenceDimension (C q))

theorem movingRegularDivisorDifferential_codimension :
    functionFieldDifferentialDimension (D q hJ).hom + 1 = functionFieldDifferentialDimension (Y q).hom := by
  have hx := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension (D q hJ).hom
  have hy := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension (Y q).hom
  rw [← hx,← hy,movingRegularDivisorDimension q hJ,movingRegularAmbientDimension q]

local instance movingThomAmbientMetrizable : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
local instance movingThomRegularAmbientMetrizable : MetrizableSpace (schemeComplexPoints (Y q)) :=
  (movingRegularAmbientPointHomeomorph q).symm.isEmbedding.metrizableSpace

private abbrev Z := schemeClosedImmersion (i q hJ) 1 (movingRegularDivisorDifferential_codimension q hJ)
private abbrev P := TopCat.of (schemeComplexPoints (D q hJ))
private abbrev B := TopCat.of (schemeComplexPoints (Y q))
private abbrev V := (Z q hJ).regularThomComplementOpen
private abbrev R := relativeSingularCochains Q (B q) (V q hJ : Set (B q))
private abbrev thomCocycle := Classical.choose (cochainClass_surjective (R q hJ) 2 (Z q hJ).regularThomClass)
private theorem thomCocycle_class : cochainClass (R q hJ) 2 (thomCocycle q hJ) = (Z q hJ).regularThomClass :=
  Classical.choose_spec (cochainClass_surjective (R q hJ) 2 (Z q hJ).regularThomClass)

/-- The ordinary Thom comparison of the actual codimension-one regular
cubic inclusion, defined by the complex normal orientation. -/
def movingRegularDivisorThomIso : singularCohomology Q (P q hJ) 4 ≅
    relativeSingularCohomology Q (B q) (range (schemeComplexPoints.map (i q hJ)))ᶜ 6 :=
  closedImmersionCompactThomIso (Z q hJ) (thomCocycle q hJ) (thomCocycle_class q hJ) 4

/-- The Thom representative has support on the image of the original
compact support in the regular divisor. -/
theorem movingRegularDivisorThomIso_stage (K : Compacts (P q hJ))
    (b : relativeSingularCohomology Q (P q hJ) (K : Set (P q hJ))ᶜ 4) :
    ∃ y : relativeSingularCohomology Q (B q) ((schemeComplexPoints.map (i q hJ)) '' (K : Set (P q hJ)))ᶜ 6,
      relativeSingularCohomologyMap Q (𝟙 (B q)) (A := (range (schemeComplexPoints.map (i q hJ)))ᶜ)
        (B := ((schemeComplexPoints.map (i q hJ)) '' (K : Set (P q hJ)))ᶜ)
        (fun _ hx ⟨v,_,hv⟩ => hx ⟨v,hv⟩) 6 y =
        (movingRegularDivisorThomIso q hJ).hom (relativeCohomologyInclusion Q (P q hJ) (K : Set (P q hJ))ᶜ 4 b) := by
  let e := regularSourceCompactThomStageIso (Z q hJ) (thomCocycle q hJ) (thomCocycle_class q hJ) K 4
  refine ⟨e.hom b,?_⟩
  exact (ConcreteCategory.congr_hom
    (closedImmersionCompactThomIso_stage (Z q hJ) (thomCocycle q hJ) (thomCocycle_class q hJ) K 4) b).symm

#print axioms movingRegularDivisorDifferential_codimension
#print axioms movingRegularDivisorThomIso
#print axioms movingRegularDivisorThomIso_stage

end
end MumfordUpstream.CubicAmbientTopology
