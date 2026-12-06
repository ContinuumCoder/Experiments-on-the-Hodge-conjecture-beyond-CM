import MumfordUpstream.CubicWitnessStrictCodimension
import MumfordUpstream.CubicWitnessOddStrictLift
import MumfordUpstream.ClosedComplexImmersionThomGlobal
import OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass

/-! The native complex Thom isomorphism identifies degree-six supported
cohomology with the degree-four Betti cohomology of the very same compact
strict divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicFormsModel CubicAlgebraicAmbient
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Betti.AffineDimension.Realization
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open ClosedComplexImmersionThomGlobal

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalStrictTransformOver h₀ h₁ hA hdet D hD
private abbrev Y := witnessCompactModificationOver h₀ h₁ hA hdet D hD
private abbrev i := witnessGlobalStrictInclusion h₀ h₁ hA hdet D hD
private abbrev μ := witnessModificationStructure h₀ h₁ hA hdet D hD
private abbrev σ := witnessStrictStructure h₀ h₁ hA hdet D hD
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev B := witnessGlobalStrictComplement h₀ h₁ hA hdet D hD
private abbrev AY := TopCat.of (schemeComplexPoints (Y h₀ h₁ hA hdet D hD))
private abbrev AX := TopCat.of (schemeComplexPoints (X h₀ h₁ hA hdet D hD))

local instance : IsIntegral (X h₀ h₁ hA hdet D hD).left := witnessStrict_isIntegral h₀ h₁ hA hdet D hD
local instance : IsIntegral (Y h₀ h₁ hA hdet D hD).left := witnessModification_isIntegral h₀ h₁ hA hdet D hD

private theorem modificationOver_hom_eq : (Y h₀ h₁ hA hdet D hD).hom = μ h₀ h₁ hA hdet D hD := by
  change (M h₀ h₁ hA hdet D hD).toBase ≫
    (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ) =
    (M h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex
  rw [cubicAmbient_structure_eq]

private theorem strictOver_hom_eq : (X h₀ h₁ hA hdet D hD).hom = σ h₀ h₁ hA hdet D hD := by
  change witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫ (Y h₀ h₁ hA hdet D hD).hom = _
  rw [modificationOver_hom_eq]

private theorem witnessModificationBetti_metrizable : MetrizableSpace (schemeComplexPoints (Y h₀ h₁ hA hdet D hD)) := by
  let y := Y h₀ h₁ hA hdet D hD
  let v := witnessModifiedAmbientVariety h₀ h₁ hA hdet D hD
  have hy : y.hom = μ h₀ h₁ hA hdet D hD := modificationOver_hom_eq h₀ h₁ hA hdet D hD
  let hY : Smooth y.hom := hy.symm ▸ witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let YP : IntegralProjective.IntegralProjectiveVariety :=
    ⟨⟨y.left, y.hom, hy.symm ▸ v.presentation.projective, hY⟩,
        witnessModification_isIntegral h₀ h₁ hA hdet D hD⟩
  exact OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable YP

private theorem witnessAffineDifferentialDimension_eq :
    functionFieldDifferentialDimension (X h₀ h₁ hA hdet D hD).hom + 1 =
      functionFieldDifferentialDimension (Y h₀ h₁ hA hdet D hD).hom := by
  let x := X h₀ h₁ hA hdet D hD
  let y := Y h₀ h₁ hA hdet D hD
  let σ₀ := σ h₀ h₁ hA hdet D hD
  let μ₀ := μ h₀ h₁ hA hdet D hD
  let : IsIntegral (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD) :=
    witnessStrict_isIntegral h₀ h₁ hA hdet D hD
  let : IsIntegral (M h₀ h₁ hA hdet D hD).globalModel := witnessModification_isIntegral h₀ h₁ hA hdet D hD
  let : LocallyOfFiniteType μ₀ :=
    (witnessModifiedAmbientVariety h₀ h₁ hA hdet D hD).presentation.projective.finiteType.1
  change functionFieldDifferentialDimension x.hom + 1 = functionFieldDifferentialDimension y.hom
  rw [strictOver_hom_eq, modificationOver_hom_eq]
  have hDx := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension σ₀
  have hDy := TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension μ₀
  have hc : TranscendenceDimension.schemeTranscendenceDimension μ₀ -
      TranscendenceDimension.schemeTranscendenceDimension σ₀ = 1 :=
    witnessStrictStructure_codimension h₀ h₁ hA hdet D hD
  rw [hDx,hDy] at hc
  change functionFieldDifferentialDimension σ₀ + 1 = functionFieldDifferentialDimension μ₀
  omega

/-- The actual ordinary Betti group and the actual supported group, with
normalization given by the complex Thom class of the strict immersion. -/
def witnessStrictThomIso (hS : Smooth (σ h₀ h₁ hA hdet D hD)) :
    singularCohomology Q (AX h₀ h₁ hA hdet D hD) 4 ≅
      relativeSingularCohomology Q (AY h₀ h₁ hA hdet D hD) (B h₀ h₁ hA hdet D hD) 6 := by
  let x := X h₀ h₁ hA hdet D hD
  let y := Y h₀ h₁ hA hdet D hD
  let inc : x ⟶ y := i h₀ h₁ hA hdet D hD
  have hy : y.hom = μ h₀ h₁ hA hdet D hD := modificationOver_hom_eq h₀ h₁ hA hdet D hD
  have hx : x.hom = σ h₀ h₁ hA hdet D hD := strictOver_hom_eq h₀ h₁ hA hdet D hD
  let hY : Smooth y.hom := hy.symm ▸ witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  let : Smooth x.hom := hx.symm ▸ hS
  let : IsClosedImmersion inc.left := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : MetrizableSpace (schemeComplexPoints y) :=
    witnessModificationBetti_metrizable h₀ h₁ hA hdet D hD
  exact schemeClosedImmersionThomIso inc 1 4 (witnessAffineDifferentialDimension_eq h₀ h₁ hA hdet D hD)

/-- An odd rational intersection class is represented by a degree-four
class of the actual smooth strict divisor through the complex Thom map. -/
theorem witnessOddIH_has_strictBettiLift (hS : Smooth (σ h₀ h₁ hA hdet D hD))
    (x : compactWitnessIH4) (hx : compactWitnessSignIH4 x = -x) :
    let T := AY h₀ h₁ hA hdet D hD
    let O := (ambientComplement : Set ambientTop)
    let r := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
    ∃ z : singularCohomology Q (AX h₀ h₁ hA hdet D hD) 4,
      relativeSingularCohomologyMap Q (𝟙 T) (A := r ⁻¹' O) (B := B h₀ h₁ hA hdet D hD)
        (fun _ hy => compactProjection_complement h₀ h₁ hA hdet D hD hy) 6
        ((witnessStrictThomIso h₀ h₁ hA hdet D hD hS).hom z) =
      relativeSingularCohomologyMap Q r (A := r ⁻¹' O) (B := O) (fun _ hy => hy) 6
        (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  obtain ⟨y,_,hy⟩ := witnessGlobalAlgebraicStrict_relative_odd_lift h₀ h₁ hA hdet D hD x hx
  let e := witnessStrictThomIso h₀ h₁ hA hdet D hD hS
  refine ⟨e.inv y,?_⟩
  rw [show e.hom (e.inv y) = y from ConcreteCategory.congr_hom e.inv_hom_id y]
  exact hy

#print axioms witnessStrictThomIso
#print axioms witnessOddIH_has_strictBettiLift

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
