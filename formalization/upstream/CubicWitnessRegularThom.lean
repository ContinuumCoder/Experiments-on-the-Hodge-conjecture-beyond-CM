import MumfordUpstream.CubicWitnessRegularAmbientScheme
import MumfordUpstream.CubicWitnessCompactDimension
import MumfordUpstream.ClosedImmersionCompactThom
import OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion

/-! The ordinary Thom isomorphism of the actual smooth divisor in the
original ambient scheme with its two singular points removed. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicAmbientSeparation CubicAlgebraicAmbient CubicAlgebraicFormsModel
open ClosedImmersionCompactThom
open CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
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
set_option maxHeartbeats 1500000

private abbrev X := witnessOriginalRegularOver
private abbrev Y := witnessRegularAmbientOver
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev i := witnessRegularDivisorInclusion
private abbrev c := cubicDivisorProjection witnessCoefficients ≫ structureMap ℂ

local instance : Nonempty Y.left :=
  Nonempty.map i.left (inferInstance : Nonempty X.left)

local instance : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private theorem regularAmbientDimension :
    TranscendenceDimension.schemeTranscendenceDimension Y.hom = 5 := by
  let j := witnessRegularAmbientInclusion
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left compactAmbientSchemeOver.hom
  rw [Over.w j] at h
  rw [show compactAmbientSchemeOver.hom = cubicAmbientToComplex from cubicAmbient_structure_eq.symm] at h
  exact h.trans witnessCompactAmbient_transcendenceDimension

private theorem regularDivisorDimension :
    TranscendenceDimension.schemeTranscendenceDimension X.hom = 4 := by
  let j := witnessOriginalRegularInclusion
  let : IsIntegral compactWitnessSchemeOver.left := witnessCompactCubic_isIntegral
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left compactWitnessSchemeOver.hom
  rw [Over.w j] at h
  have hc : compactWitnessSchemeOver.hom = c := (Category.assoc _ _ _).symm
  rw [hc] at h
  exact h.trans witnessCompactCubic_transcendenceDimension

theorem witnessRegularDivisorNativeModel_finrank :
    Module.finrank ℂ (OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness.NativeModel X) = 4 := by
  change Module.finrank ℂ (Fin (functionFieldDifferentialDimension X.hom) → ℂ) = 4
  rw [Module.finrank_pi,Fintype.card_fin,
    ← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension X.hom]
  exact regularDivisorDimension

theorem witnessRegularDivisorDifferential_codimension :
    functionFieldDifferentialDimension X.hom + 1 = functionFieldDifferentialDimension Y.hom := by
  have hx := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension X.hom
  have hy := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension Y.hom
  rw [← hx, ← hy, regularDivisorDimension, regularAmbientDimension]

local instance : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
local instance : MetrizableSpace (schemeComplexPoints Y) :=
  witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev Z := schemeClosedImmersion i 1 witnessRegularDivisorDifferential_codimension
private abbrev A := TopCat.of (schemeComplexPoints X)
private abbrev B := TopCat.of (schemeComplexPoints Y)
private abbrev V := Z.regularThomComplementOpen
private abbrev C := relativeSingularCochains Q B (V : Set B)
private abbrev thomCocycle := Classical.choose (cochainClass_surjective C 2 Z.regularThomClass)
private theorem thomCocycle_class : cochainClass C 2 thomCocycle = Z.regularThomClass :=
  Classical.choose_spec (cochainClass_surjective C 2 Z.regularThomClass)

/-- The actual regular cubic has the complex-oriented codimension-one
Thom comparison over its original punctured algebraic ambient. -/
def witnessRegularDivisorThomIso : singularCohomology Q A 4 ≅
    relativeSingularCohomology Q B (Set.range (schemeComplexPoints.map i))ᶜ 6 :=
  closedImmersionCompactThomIso Z thomCocycle thomCocycle_class 4

/-- Forgetting the prescribed compact support commutes with the same
regular divisor Thom map used after excision of the two singular points. -/
theorem witnessRegularDivisorThomIso_stage (K : Compacts A)
    (b : relativeSingularCohomology Q A (K : Set A)ᶜ 4) :
    ∃ y : relativeSingularCohomology Q B ((schemeComplexPoints.map i) '' (K : Set A))ᶜ 6,
      relativeSingularCohomologyMap Q (𝟙 B) (A := (Set.range (schemeComplexPoints.map i))ᶜ)
        (B := ((schemeComplexPoints.map i) '' (K : Set A))ᶜ)
        (fun _ hx ⟨v, _, hv⟩ => hx ⟨v, hv⟩) 6 y =
        witnessRegularDivisorThomIso.hom (relativeCohomologyInclusion Q A (K : Set A)ᶜ 4 b) := by
  let e := regularSourceCompactThomStageIso Z thomCocycle thomCocycle_class K 4
  refine ⟨e.hom b, ?_⟩
  exact (ConcreteCategory.congr_hom
    (closedImmersionCompactThomIso_stage Z thomCocycle thomCocycle_class K 4) b).symm

#print axioms witnessRegularDivisorDifferential_codimension
#print axioms witnessRegularDivisorThomIso
#print axioms witnessRegularDivisorThomIso_stage

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
