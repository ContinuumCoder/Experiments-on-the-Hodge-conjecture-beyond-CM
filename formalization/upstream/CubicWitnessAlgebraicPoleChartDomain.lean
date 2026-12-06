import MumfordUpstream.CubicAmbientPivotAnalyticEquation
import MumfordUpstream.CubicWitnessOriginalGlobalHolomorphic
import MumfordUpstream.HolomorphicExteriorImageRestriction

/-! The chosen pivot chart, the ordinary complement, and the native
algebraic punctured chart are compared by the same holomorphic maps. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientTopology CubicCompactPivotChart
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

private abbrev Z := compactAmbientSchemeOver
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev Y := witnessOriginalComplementOver
private abbrev j := witnessOriginalComplementInclusion
private abbrev U (a : AmbientChartIndex) : Z.left.Opens := ambientPivotChart a.1 a.2 ''ᵁ ⊤

abbrev witnessPivotNativeOpen (a : AmbientChartIndex) : Y.left.Opens := j.left ⁻¹ᵁ U a
abbrev witnessPivotAnalyticDomain (a : AmbientChartIndex) := chartPreimageOpen a ⊤
abbrev witnessPivotAnalyticPuncture (a : AmbientChartIndex) := witnessPivotAnalyticDomain a ⊓ affineComplement a

theorem witnessPivotNativeOpen_image_le (a : AmbientChartIndex) :
    V.ι ''ᵁ witnessPivotNativeOpen a ≤ U a := V.ι.image_preimage_le (U a)

def witnessPivotAnalyticMap (a : AmbientChartIndex) (x : witnessPivotAnalyticDomain a) :
    AffineIsoEvaluation.analyticOpen Z (U a) := ambientPivotAnalyticOpenMap a x.val

theorem witnessPivotAnalyticMap_contMDiff (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel Z) ∞ (witnessPivotAnalyticMap a) :=
  (ambientPivotAnalyticOpenMap_contMDiff a).comp contMDiff_subtype_val

def witnessPivotComplementToNative (a : AmbientChartIndex) (x : witnessPivotAnalyticPuncture a) :
    AffineIsoEvaluation.analyticOpen Y (witnessPivotNativeOpen a) := by
  let z := chartParametrizationOnComplement a ⊤ (witnessPivotAnalyticDomain a) le_rfl x
  let y := witnessOriginalComplementComparisonOnTop z
  refine ⟨y.val,?_⟩
  change schemeComplexPoints.underlying (schemeComplexPoints.map j y.val) ∈ U a
  have h := witnessOriginalComplementHomeomorph_inclusion
    (⟨z.val,z.property.2⟩ : ambientComplement)
  change schemeComplexPoints.map j y.val = compactAmbientPointHomeomorph (ambientChartParametrization a x.val) at h
  rw [h,← ambientPivotAnalyticOpenMap_val]
  exact (ambientPivotAnalyticOpenMap a x.val).property

theorem witnessPivotComplementToNative_contMDiff (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞ (witnessPivotComplementToNative a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  let f := chartParametrizationOnComplement a ⊤ (witnessPivotAnalyticDomain a) le_rfl
  change ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞
    ((Subtype.val : AffineIsoEvaluation.analyticOpen Y ⊤ → schemeComplexPoints Y) ∘
      witnessOriginalComplementComparisonOnTop ∘ f)
  exact contMDiff_subtype_val.comp (witnessOriginalComplementComparisonOnTop_holomorphic.comp
    (chartParametrizationOnComplement_contMDiff a ⊤ (witnessPivotAnalyticDomain a) le_rfl))

theorem witnessPivotAnalyticOpenMap_onComplement (a : AmbientChartIndex) (x : witnessPivotAnalyticPuncture a) :
    EvaluationNaturality.analyticOpenMap j (U a) (witnessPivotNativeOpen a) le_rfl (witnessPivotComplementToNative a x) =
      witnessPivotAnalyticMap a ⟨x.val,x.property.1⟩ := by
  apply Subtype.ext
  change schemeComplexPoints.map j (witnessPivotComplementToNative a x).val = (ambientPivotAnalyticOpenMap a x.val).val
  rw [ambientPivotAnalyticOpenMap_val]
  exact witnessOriginalComplementHomeomorph_inclusion
    (⟨ambientChartParametrization a x.val,(chartParametrizationOnComplement a ⊤ (witnessPivotAnalyticDomain a) le_rfl x).property.2⟩ : ambientComplement)

#print axioms witnessPivotComplementToNative_contMDiff
#print axioms witnessPivotAnalyticOpenMap_onComplement

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
