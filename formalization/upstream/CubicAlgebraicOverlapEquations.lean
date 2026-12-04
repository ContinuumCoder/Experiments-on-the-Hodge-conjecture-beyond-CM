import MumfordUpstream.CubicAlgebraicDivisorCharts
import OAI.AlgebraicGeometry.SheafCohomology.Projective.CoordinateExtensions

/-! # Pullback of the normalized cubic equations on the common base -/

namespace MumfordUpstream.CubicAlgebraicOverlapEquations

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts CubicProjectiveBaseTransition
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev sourceGrading := gradedCoordinates chartBase
abbrev overlapGrading := gradedCoordinates overlapBase

abbrev finiteGradedPullback : sourceGrading →+*ᵍ overlapGrading :=
  (coordinateScaleGraded finiteCoordinateScales).comp
    ((coefficientGraded baseInversion.toRingHom).comp (coefficientGraded (algebraMap chartBase overlapBase)))

abbrev infinityGradedPullback : sourceGrading →+*ᵍ overlapGrading :=
  coefficientGraded (algebraMap chartBase overlapBase)

def finiteScalingCoefficient (i : Fin 5) : MvPolynomial (Fin 5) overlapBase :=
  C (finiteCoordinateScales i : overlapBase)

theorem finiteScalingCoefficient_homogeneous (i : Fin 5) :
    finiteScalingCoefficient i ∈ overlapGrading 0 := isHomogeneous_C (Fin 5) (finiteCoordinateScales i : overlapBase)

@[simp] theorem finiteGradedPullback_X (i : Fin 5) :
    finiteGradedPullback (X i) = finiteScalingCoefficient i * X i := by
  simp [finiteGradedPullback, finiteScalingCoefficient, GradedRingHom.comp_apply]

def overlapCubicForm (A : CubicCoefficients ℂ) : overlapGrading 3 :=
  ⟨infinityGradedPullback (infinityHomogeneousCubic A),
    infinityGradedPullback.map_mem (infinityHomogeneousCubic A).property⟩

private abbrev scaledGrading (i : Fin 5) := Away overlapGrading (finiteGradedPullback (X i))

def normalizeFiniteChart (i : Fin 5) :
    Away overlapGrading (X i) →+* scaledGrading i :=
  awayMap overlapGrading (finiteScalingCoefficient_homogeneous i)
    ((finiteGradedPullback_X i).trans (mul_comm _ _))

def finiteEquationOnOverlap (A : CubicCoefficients ℂ) (i : Fin 5) : scaledGrading i :=
  Away.map finiteGradedPullback (X i) (cubicChartFraction (finiteHomogeneousCubic A) i)

private def awayConstant {R : Type} [CommRing R] {s : MvPolynomial (Fin 5) R}
    (hs : s ∈ gradedCoordinates R 1) (a : R) : Away (gradedCoordinates R) s :=
  Away.mk (gradedCoordinates R) hs 0 (C a) (isHomogeneous_C (Fin 5) a)

private theorem awayConstant_val {R : Type} [CommRing R] {s : MvPolynomial (Fin 5) R}
    (hs : s ∈ gradedCoordinates R 1) (a : R) :
    (awayConstant hs a).val = Localization.mk (C a) 1 := by
  change Localization.mk (C a) (⟨s ^ 0, 0, rfl⟩ : Submonoid.powers s) = Localization.mk (C a) 1
  exact congrArg (Localization.mk (C a)) (Subtype.ext (pow_zero s))

private theorem awayConstant_mul {R : Type} [CommRing R] {s : MvPolynomial (Fin 5) R}
    (hs : s ∈ gradedCoordinates R 1) (a b : R) :
    awayConstant hs a * awayConstant hs b = awayConstant hs (a * b) := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul, awayConstant_val, awayConstant_val, awayConstant_val, Localization.mk_mul, ← map_mul, mul_one]

private theorem awayConstant_one {R : Type} [CommRing R] {s : MvPolynomial (Fin 5) R}
    (hs : s ∈ gradedCoordinates R 1) : awayConstant hs (1 : R) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [awayConstant_val, val_one, map_one, Localization.mk_one]

private theorem awayConstant_isUnit {R : Type} [CommRing R] {s : MvPolynomial (Fin 5) R}
    (hs : s ∈ gradedCoordinates R 1) (u : Rˣ) : IsUnit (awayConstant hs (u : R)) :=
  ⟨⟨awayConstant hs (u : R), awayConstant hs (↑u⁻¹ : R),
    (awayConstant_mul hs _ _).trans ((congrArg (awayConstant hs) u.mul_inv).trans (awayConstant_one hs)),
    (awayConstant_mul hs _ _).trans ((congrArg (awayConstant hs) u.inv_mul).trans (awayConstant_one hs))⟩, rfl⟩

private theorem scaledCoordinateHomogeneous (i : Fin 5) :
    finiteGradedPullback (X i) ∈ overlapGrading 1 :=
  finiteGradedPullback.map_mem (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one chartBase i)

private def overlapScalarUnit (i : Fin 5) : overlapBaseˣ := cubicParameterUnit * finiteCoordinateScales i ^ 3

def overlapEquationUnit (i : Fin 5) : scaledGrading i :=
  awayConstant (scaledCoordinateHomogeneous i) (overlapScalarUnit i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 350000 in
theorem normalized_overlap_equations (A : CubicCoefficients ℂ) (i : Fin 5) :
    normalizeFiniteChart i (cubicChartFraction (overlapCubicForm A) i) =
      overlapEquationUnit i * finiteEquationOnOverlap A i := by
  apply HomogeneousLocalization.val_injective
  simp only [normalizeFiniteChart, cubicChartFraction, finiteEquationOnOverlap, overlapEquationUnit, awayConstant,
    awayMap_mk, Away.map_mk, HomogeneousLocalization.val_mul, Away.val_mk, overlapScalarUnit,
    Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, pow_zero]
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  have h := homogeneousCubic_transition A
  change C (cubicParameterUnit : overlapBase) * finiteGradedPullback (finiteHomogeneousCubic A) =
    (overlapCubicForm A : MvPolynomial (Fin 5) overlapBase) at h
  rw [← h, finiteScalingCoefficient]
  ring

theorem overlapEquationUnit_isUnit (i : Fin 5) : IsUnit (overlapEquationUnit i) :=
  awayConstant_isUnit (scaledCoordinateHomogeneous i) (overlapScalarUnit i)

#print axioms normalized_overlap_equations
#print axioms overlapEquationUnit_isUnit

end

end MumfordUpstream.CubicAlgebraicOverlapEquations
