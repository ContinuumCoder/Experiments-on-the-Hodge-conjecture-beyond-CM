import MumfordUpstream.CubicRelativeOverlapTransition
import MumfordUpstream.CubicRelativeProjectiveForms
import MumfordUpstream.ProjectiveCubicOverlapKernel
import MumfordUpstream.TwoChartClosedImmersionGlue
import MumfordUpstream.CubicRelativeCorrectedAmbient

/-! The compact cubic over the parameter ring is a closed subscheme of the actual relative ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicEquations CubicAlgebraicDivisorCharts CubicAlgebraicDivisorOverlap
open CubicProjectiveBaseTransition Mumford.CubicDivisorTransition

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

variable {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev I (A : CubicCoefficients R) (j : Bool) := cubicChartImmersion (relativeChartCubicForm A j)

private theorem relativeOverlap_divisor_sameKernel (A : CubicCoefficients R) :
    (pullback.snd (I A false) (relativeOverlapToChart R false)).ker =
      (pullback.snd (I A true) (relativeOverlapToChart R true)).ker := by
  change (pullback.snd (I A false) (relativeOverlapToFinite R)).ker =
    (pullback.snd (I A true) (relativeOverlapToInfinity R)).ker
  rw [relativeOverlapToFinite_eq_projMap]
  have hOpen : IsOpenImmersion (Proj.map (relativeFiniteGraded R) (relativeFiniteGraded_irrelevant R)) :=
    (relativeOverlapToFinite_eq_projMap R) ▸ inferInstanceAs (IsOpenImmersion (relativeOverlapToFinite R))
  let : IsOpenImmersion (Proj.map (relativeFiniteGraded R) (relativeFiniteGraded_irrelevant R)) := hOpen
  let : IsOpenImmersion (Proj.map (relativeInfinityGraded R) (relativeInfinityGraded_irrelevant R)) :=
    inferInstanceAs (IsOpenImmersion (relativeOverlapToInfinity R))
  have hF (j : Fin 5) : relativeFiniteGraded R (X j) =
      C (relativeCoordinateScales (R := R) j : LaurentPolynomial R) * X j := by
    simp only [relativeFiniteGraded,relativeInfinityGraded,GradedRingHom.comp_apply,
      coefficientGraded_X,coordinateScaleGraded_X]
  have hG (j : Fin 5) : relativeInfinityGraded R (X j) = X j := coefficientGraded_X _ j
  exact cubicOverlap_equalKernel (relativeFiniteGraded R) (relativeInfinityGraded R)
    (relativeFiniteGraded_irrelevant R) (relativeInfinityGraded_irrelevant R)
    (relativeChartCubicForm A false) (relativeChartCubicForm A true) (relativeCoordinateScales (R := R))
    (relativeParameterUnit (R := R)) hF hG (relativeChartCubic_transition A)

/-- A glued closed immersion together with its two original closed charts. -/
structure ClosedImmersionOnTwoCharts {X : Scheme.{0}} {Y Z : Bool → Scheme.{0}}
    (i : ∀ j, Y j ⟶ Z j) (a : ∀ j, Z j ⟶ X) where
  scheme : Scheme.{0}
  inclusion : scheme ⟶ X
  closed : IsClosedImmersion inclusion
  chart : ∀ j, Y j ⟶ scheme
  chart_pullback : ∀ j, IsPullback (chart j) (i j) inclusion (a j)

/-- A compact relative divisor whose two restrictions are the genuine
homogeneous cubic schemes with the specified coefficients. -/
abbrev RelativeClosedCubic (A : CubicCoefficients R) := ClosedImmersionOnTwoCharts (I A) (cubicRelativeChartEmbedding R)

theorem exists_relativeClosedCubic (A : CubicCoefficients R) : Nonempty (RelativeClosedCubic A) := by
  obtain ⟨Y,f,hf,a,ha⟩ := exists_closedImmersion_glued_twoCharts (cubicRelativeChartEmbedding R)
    (relativeOverlapToChart R) (I A) (relativeOverlap_divisor_sameKernel A)
    (cubicRelativeOverlapEmbedding R) (relativeOverlapToChart_comm R)
    (cubicRelativeChartEmbedding_cover R) (cubicRelativeOverlapEmbedding_range R)
  exact ⟨⟨Y,f,hf,a,ha⟩⟩

theorem RelativeClosedCubic.proper [Nontrivial R] {A : CubicCoefficients R} (C : RelativeClosedCubic A) :
    IsProper (C.inclusion ≫ cubicRelativeAmbientProjection R) := by
  let : IsClosedImmersion C.inclusion := C.closed
  infer_instance

#print axioms exists_relativeClosedCubic
#print axioms RelativeClosedCubic.proper

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
