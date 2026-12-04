import MumfordUpstream.CyclicPeriodCompactAnalytic
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveVarietyCompactness
import OAI.NumberTheory.PiExponent.Ampleness.AmpleFiniteProjectiveEmbedding

/-! The ordinary complex points of the proper period curves are compact. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.PiExponent OAI.PiExponent.CurveNormalizationModel
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private theorem standardProjectiveStructureMap (n : ℕ) :
    polynomialProjectiveProjection ℂ (Fin (n + 1)) =
      Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase n := rfl

theorem compactPeriodProjectivePresentation_nonempty :
    Nonempty (Foundations.Scheme.SmoothProjective.ProjectivePresentation
      (compactPeriodCurve b p hp) (compactPeriodStructureMap b p hp)) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : Nonempty (compactPeriodCurve b p hp) := ⟨genericPoint (compactPeriodCurve b p hp)⟩
  let : IsProper (compactPeriodStructureMap b p hp) := compactPeriodStructureMap_isProper b p hp
  let H := parameterCurvePolarization (parameter b p) (parameter_transcendental b p)
  have hH : H.IsAmple :=
    parameterCurvePolarization_ample (parameter b p) (parameter_transcendental b p)
  obtain ⟨n, j, hj, hj_base⟩ :=
    NumericalAmpleness.ample_finite_projective_embedding (compactPeriodStructureMap b p hp) H hH
  refine ⟨⟨n, j, hj, ?_⟩⟩
  rw [← standardProjectiveStructureMap]
  exact hj_base

/-- Compactness of the actual ordinary topology, obtained from the
projective embedding over the original structure map. -/
theorem compactPeriodPoints_compactSpace :
    CompactSpace (schemeComplexPoints (compactPeriodOver b p hp)) := by
  obtain ⟨P⟩ := compactPeriodProjectivePresentation_nonempty b p hp
  exact P.compactSpace_complexPoints

theorem compactPeriodPoints_t2Space :
    T2Space (schemeComplexPoints (compactPeriodOver b p hp)) := by
  obtain ⟨P⟩ := compactPeriodProjectivePresentation_nonempty b p hp
  exact P.t2Space_complexPoints

#print axioms compactPeriodProjectivePresentation_nonempty
#print axioms compactPeriodPoints_compactSpace
#print axioms compactPeriodPoints_t2Space

end

end MumfordUpstream.CyclicPeriodCompactCurve
