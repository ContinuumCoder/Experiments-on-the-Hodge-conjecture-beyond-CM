import MumfordUpstream.GaussianAuxiliaryAffinePoints
import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters
import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
import OAI.AlgebraicGeometry.HodgeConjecture.Products

/-! The two actual Gaussian auxiliary normalizations are smooth
projective curves. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem finiteParameter_underlying (t : ℂ) :
    schemeComplexPoints.underlying (finiteParameterPoint t) = ProjectiveLine.chartMap ℂ false
      (affineComplexPoints.toPrimeSpectrum (A := ℂ[X]) (Polynomial.aeval t)) := by
  change schemeComplexPoints.underlying (schemeComplexPoints.affinePointMap
    (CommAlgCat.of ℂ ℂ[X]) finiteParameterChartOver (Polynomial.aeval t)) = _
  exact schemeComplexPoints.underlying_affinePointMap (CommAlgCat.of ℂ ℂ[X])
    finiteParameterChartOver (Polynomial.aeval t)

private theorem finiteParameter_underlying_injective :
    Function.Injective (fun t : ℂ => schemeComplexPoints.underlying (finiteParameterPoint t)) := by
  intro a b h
  change schemeComplexPoints.underlying (finiteParameterPoint a) =
    schemeComplexPoints.underlying (finiteParameterPoint b) at h
  rw [finiteParameter_underlying, finiteParameter_underlying] at h
  have h' := (ProjectiveLine.chartMap ℂ false).isOpenEmbedding.injective h
  have h₀ : X - C a ∈ (affineComplexPoints.toPrimeSpectrum (A := ℂ[X]) (Polynomial.aeval a)).asIdeal := by
    change Polynomial.aeval a (X - C a) = 0
    simp
  rw [h'] at h₀
  change Polynomial.aeval b (X - C a) = 0 at h₀
  simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_zero, eq_comm] using h₀

private theorem finitePoint_exists_at_parameter (b : AuxiliaryCurve) (t : ℂ) :
    ∃ z : FinitePoint b, z.val.1 = t := by
  have hd : 0 < coverDegree b := by cases b <;> decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((radicand b).eval t) hd
  exact ⟨⟨(t, w), hw⟩, rfl⟩

private theorem compactCurve_nontrivial (b : AuxiliaryCurve) : Nontrivial (compactCurve b) := by
  obtain ⟨x, hx⟩ := finitePoint_exists_at_parameter b 0
  obtain ⟨y, hy⟩ := finitePoint_exists_at_parameter b 1
  refine ⟨⟨schemeComplexPoints.underlying (finitePointInclusion b x),
    schemeComplexPoints.underlying (finitePointInclusion b y), ?_⟩⟩
  intro h
  have he := congrArg (compactProjection b) h
  change schemeComplexPoints.underlying (schemeComplexPoints.map (compactProjectionOver b)
    (finitePointInclusion b x)) = schemeComplexPoints.underlying
      (schemeComplexPoints.map (compactProjectionOver b) (finitePointInclusion b y)) at he
  rw [finitePointInclusion_projection, finitePointInclusion_projection, hx, hy] at he
  exact zero_ne_one (finiteParameter_underlying_injective he)

attribute [local instance] specializationOrder

/-- Both native compact auxiliary curves are smooth of dimension one.
At every non-generic point the actual normalized stalk is a DVR. -/
theorem compactAuxiliary_smoothDimensionOne (b : AuxiliaryCurve) :
    SmoothOfRelativeDimension 1 (compactStructureMap b) := by
  let : Nontrivial (compactCurve b) := compactCurve_nontrivial b
  let : IsProper (compactStructureMap b) := compactStructureMap_isProper b
  apply NumericalDimensionOne.smooth_dimension_one_of_normal_curve
  · intro x
    by_cases hx : x = genericPoint (compactCurve b)
    · subst x
      change IsIntegrallyClosed (compactCurve b).functionField
      infer_instance
    · let := compactCurve_stalkDVR b x hx
      infer_instance
  · intro x
    have h : ringKrullDim ((compactCurve b).presheaf.stalk x) ≤ 1 := by
      by_cases hx : x = genericPoint (compactCurve b)
      · subst x
        change ringKrullDim (compactCurve b).functionField ≤ 1
        exact Ring.krullDimLE_iff.mp inferInstance
      · let := compactCurve_stalkDVR b x hx
        exact Ring.krullDimLE_iff.mp inferInstance
    rw [ringKrullDim_stalk_eq_coheight] at h
    exact_mod_cast h

def compactAuxiliaryVariety (b : AuxiliaryCurve) : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety :=
  ⟨⟨compactCurve b, compactStructureMap b, Classical.choice (compactCurve_projectivePresentation_nonempty b), by
      let : SmoothOfRelativeDimension 1 (compactStructureMap b) := compactAuxiliary_smoothDimensionOne b
      exact SmoothOfRelativeDimension.smooth 1 (compactStructureMap b)⟩, inferInstance⟩

theorem compactAuxiliaryVariety_toOver (b : AuxiliaryCurve) :
    (compactAuxiliaryVariety b).toOver = compactOver b := rfl

theorem compactAuxiliary_complexDimension (b : AuxiliaryCurve) :
    (compactAuxiliaryVariety b).complexDimension = 1 := by
  let : SmoothOfRelativeDimension 1 (compactAuxiliaryVariety b).structureMap :=
    compactAuxiliary_smoothDimensionOne b
  exact HodgeConjecture.Products.CM.SurfaceConstruction.complexDimension_eq_of_smooth _ 1

#print axioms compactAuxiliary_smoothDimensionOne
#print axioms compactAuxiliaryVariety_toOver
#print axioms compactAuxiliary_complexDimension

end

end MumfordUpstream.GaussianAuxiliaryCurves
