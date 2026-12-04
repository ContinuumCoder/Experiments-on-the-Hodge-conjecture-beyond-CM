import Mumford.CubicDivisorTransition
import MumfordUpstream.CubicAlgebraicAmbient

/-! # Homogeneous equations on the two actual relative projective charts -/

namespace MumfordUpstream.CubicAlgebraicEquations

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.CubicDivisorTransition CubicAlgebraicAmbient CubicProjectiveBaseTransition

noncomputable section

private abbrev polynomials (B : Type) [CommRing B] := MvPolynomial (Fin 5) B
private abbrev chartCoefficients : ℂ →+* polynomials chartBase := C.comp Polynomial.C
private abbrev overlapCoefficients : ℂ →+* polynomials overlapBase := C.comp LaurentPolynomial.C

variable {B : Type} [CommRing B]

private theorem finiteLinear_homogeneous (L : LinearCoefficients B) (h : B) :
    (finiteLinear (L.map (C : B →+* polynomials B)) (C h) (X 0) (X 1) (X 2) (X 3)).IsHomogeneous 1 :=
  ((((isHomogeneous_C (Fin 5) L.e).add
      ((isHomogeneous_C (Fin 5) L.eBase).mul (isHomogeneous_C (Fin 5) h))).mul (isHomogeneous_X B 0)).add
    ((isHomogeneous_C (Fin 5) L.b).mul (isHomogeneous_X B 1))).add
    ((isHomogeneous_C (Fin 5) L.f).mul (isHomogeneous_X B 2)) |>.add
    ((((isHomogeneous_C (Fin 5) L.x).add
       ((isHomogeneous_C (Fin 5) L.xBase).mul (isHomogeneous_C (Fin 5) h))).mul (isHomogeneous_X B 3)))

private theorem infinityLinear_homogeneous (L : LinearCoefficients B) (k : B) :
    (infinityLinear (L.map (C : B →+* polynomials B)) (C k) (X 0) (X 1) (X 2) (X 3)).IsHomogeneous 1 :=
  (((((isHomogeneous_C (Fin 5) L.e).mul (isHomogeneous_C (Fin 5) k)).add
      (isHomogeneous_C (Fin 5) L.eBase)).mul (isHomogeneous_X B 0)).add
    ((isHomogeneous_C (Fin 5) L.b).mul (isHomogeneous_X B 1))).add
    ((isHomogeneous_C (Fin 5) L.f).mul (isHomogeneous_X B 2)) |>.add
    (((((isHomogeneous_C (Fin 5) L.x).mul (isHomogeneous_C (Fin 5) k)).add
       (isHomogeneous_C (Fin 5) L.xBase)).mul (isHomogeneous_X B 3)))

private theorem finiteEquation_homogeneous (A : CubicCoefficients B) (h : B) :
    (finiteEquation (A.map (C : B →+* polynomials B)) (C h) (X 0) (X 1) (X 2) (X 3) (X 4)).IsHomogeneous 3 := by
  have h₀ := (isHomogeneous_X B (0 : Fin 5)).mul ((isHomogeneous_X B (4 : Fin 5)).pow 2)
  have h₁ := ((((isHomogeneous_C (Fin 5) A.lambda).mul (isHomogeneous_C (Fin 5) h)).mul
    (isHomogeneous_X B 1)).mul (finiteLinear_homogeneous A.u h)).mul (finiteLinear_homogeneous A.v h)
  have h₂ := ((((isHomogeneous_C (Fin 5) A.a5).add
    ((isHomogeneous_C (Fin 5) A.a5Base).mul (isHomogeneous_C (Fin 5) h))).mul
      (finiteLinear_homogeneous A.a6 h)).mul (finiteLinear_homogeneous A.j7 h)).mul (finiteLinear_homogeneous A.j8 h)
  exact (h₀.sub h₁).sub h₂

private theorem infinityEquation_homogeneous (A : CubicCoefficients B) (k : B) :
    (infinityEquation (A.map (C : B →+* polynomials B)) (C k) (X 0) (X 1) (X 2) (X 3) (X 4)).IsHomogeneous 3 := by
  have h₀ := (isHomogeneous_X B (0 : Fin 5)).mul ((isHomogeneous_X B (4 : Fin 5)).pow 2)
  have h₁ := (((isHomogeneous_C (Fin 5) A.lambda).mul (isHomogeneous_X B 1)).mul
    (infinityLinear_homogeneous A.u k)).mul (infinityLinear_homogeneous A.v k)
  have h₂ := (((((isHomogeneous_C (Fin 5) A.a5).mul (isHomogeneous_C (Fin 5) k)).add
    (isHomogeneous_C (Fin 5) A.a5Base)).mul
      (infinityLinear_homogeneous A.a6 k)).mul (infinityLinear_homogeneous A.j7 k)).mul (infinityLinear_homogeneous A.j8 k)
  exact (h₀.sub h₁).sub h₂

def finiteHomogeneousCubic (A : CubicCoefficients ℂ) : homogeneousSubmodule (Fin 5) chartBase 3 :=
  ⟨finiteEquation (A.map chartCoefficients) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4),
    finiteEquation_homogeneous (A.map Polynomial.C) Polynomial.X⟩

def infinityHomogeneousCubic (A : CubicCoefficients ℂ) : homogeneousSubmodule (Fin 5) chartBase 3 :=
  ⟨infinityEquation (A.map chartCoefficients) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4),
    infinityEquation_homogeneous (A.map Polynomial.C) Polynomial.X⟩

private def evaluationVector (z : chartBase) : Fin 5 → chartBase := ![1, 0, 0, 0, z]

private theorem eval_chartCoefficients (A : CubicCoefficients ℂ) (z : chartBase) :
    (A.map chartCoefficients).map (MvPolynomial.eval (evaluationVector z)) = A.map Polynomial.C := by
  simp [chartCoefficients, CubicCoefficients.map, LinearCoefficients.map]

private theorem eval_finiteCubic (A : CubicCoefficients ℂ) (z : chartBase) :
    MvPolynomial.eval (evaluationVector z) (finiteHomogeneousCubic A : polynomials chartBase) =
      finiteEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 z := by
  change MvPolynomial.eval (evaluationVector z) (finiteEquation _ _ _ _ _ _ _) = _
  rw [map_finiteEquation, eval_chartCoefficients]
  simp [evaluationVector]

private theorem eval_infinityCubic (A : CubicCoefficients ℂ) (z : chartBase) :
    MvPolynomial.eval (evaluationVector z) (infinityHomogeneousCubic A : polynomials chartBase) =
      infinityEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 z := by
  change MvPolynomial.eval (evaluationVector z) (infinityEquation _ _ _ _ _ _ _) = _
  rw [map_infinityEquation, eval_chartCoefficients]
  simp [evaluationVector]

theorem finiteHomogeneousCubic_ne_zero (A : CubicCoefficients ℂ) :
    (finiteHomogeneousCubic A : polynomials chartBase) ≠ 0 := by
  intro h
  have h₁ := eval_finiteCubic A 1
  have h₀ := eval_finiteCubic A 0
  rw [h, map_zero] at h₀ h₁
  have hd : finiteEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 1 -
      finiteEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 0 = 1 := by
    unfold finiteEquation
    ring
  rw [← h₀, ← h₁, sub_zero] at hd
  exact zero_ne_one hd

theorem infinityHomogeneousCubic_ne_zero (A : CubicCoefficients ℂ) :
    (infinityHomogeneousCubic A : polynomials chartBase) ≠ 0 := by
  intro h
  have h₁ := eval_infinityCubic A 1
  have h₀ := eval_infinityCubic A 0
  rw [h, map_zero] at h₀ h₁
  have hd : infinityEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 1 -
      infinityEquation (A.map Polynomial.C) Polynomial.X 1 0 0 0 0 = 1 := by
    unfold infinityEquation
    ring
  rw [← h₀, ← h₁, sub_zero] at hd
  exact zero_ne_one hd

def finitePolynomialPullback : polynomials chartBase →+* polynomials overlapBase :=
  (coordinateScaleGraded finiteCoordinateScales).toRingHom.comp
    ((coefficientGraded baseInversion.toRingHom).toRingHom.comp
      (coefficientGraded (algebraMap chartBase overlapBase)).toRingHom)

def infinityPolynomialPullback : polynomials chartBase →+* polynomials overlapBase :=
  (coefficientGraded (algebraMap chartBase overlapBase)).toRingHom

private theorem finitePolynomialPullback_scalar (a : ℂ) :
    finitePolynomialPullback (chartCoefficients a) = overlapCoefficients a := by
  change coordinateScaleGraded finiteCoordinateScales (coefficientGraded baseInversion.toRingHom
    (coefficientGraded (algebraMap chartBase overlapBase) (C (Polynomial.C a)))) = C (LaurentPolynomial.C a)
  rw [coefficientGraded_C, coefficientGraded_C, coordinateScaleGraded_C]
  change C (baseInversion (Polynomial.toLaurent (Polynomial.C a))) = _
  rw [Polynomial.toLaurent_C]
  exact congrArg C (LaurentPolynomial.invert_C a)

private theorem infinityPolynomialPullback_scalar (a : ℂ) :
    infinityPolynomialPullback (chartCoefficients a) = overlapCoefficients a := by
  change coefficientGraded (algebraMap chartBase overlapBase) (C (Polynomial.C a)) = C (LaurentPolynomial.C a)
  rw [coefficientGraded_C]
  exact congrArg C (Polynomial.toLaurent_C a)

private theorem finitePolynomialPullback_parameter :
    finitePolynomialPullback (C Polynomial.X) = C (↑cubicParameterUnit⁻¹ : overlapBase) := by
  change coordinateScaleGraded finiteCoordinateScales (coefficientGraded baseInversion.toRingHom
    (coefficientGraded (algebraMap chartBase overlapBase) (C Polynomial.X))) = C (LaurentPolynomial.T (-1))
  rw [coefficientGraded_C, coefficientGraded_C, coordinateScaleGraded_C]
  exact congrArg C finiteBaseCoordinate

private theorem infinityPolynomialPullback_parameter :
    infinityPolynomialPullback (C Polynomial.X) = C (cubicParameterUnit : overlapBase) := by
  change coefficientGraded (algebraMap chartBase overlapBase) (C Polynomial.X) = C (LaurentPolynomial.T 1)
  rw [coefficientGraded_C]
  exact congrArg C Polynomial.toLaurent_X

private theorem finitePolynomialPullback_X (j : Fin 5) :
    finitePolynomialPullback (X j) = C (finiteCoordinateScales j : overlapBase) * X j := by
  change coordinateScaleGraded finiteCoordinateScales (coefficientGraded baseInversion.toRingHom
    (coefficientGraded (algebraMap chartBase overlapBase) (X j))) = _
  rw [coefficientGraded_X, coefficientGraded_X, coordinateScaleGraded_X]

private theorem infinityPolynomialPullback_X (j : Fin 5) :
    infinityPolynomialPullback (X j) = X j :=
  coefficientGraded_X (algebraMap chartBase overlapBase) j

private theorem finitePolynomialPullback_coefficients (A : CubicCoefficients ℂ) :
    (A.map chartCoefficients).map finitePolynomialPullback = A.map overlapCoefficients := by
  simp only [CubicCoefficients.map, LinearCoefficients.map, finitePolynomialPullback_scalar]

private theorem infinityPolynomialPullback_coefficients (A : CubicCoefficients ℂ) :
    (A.map chartCoefficients).map infinityPolynomialPullback = A.map overlapCoefficients := by
  simp only [CubicCoefficients.map, LinearCoefficients.map, infinityPolynomialPullback_scalar]

/-- In the homogeneous coordinate ring on the common Laurent base,
the two cubic forms differ by the single base unit from the manuscript. -/
theorem homogeneousCubic_transition (A : CubicCoefficients ℂ) :
    C (cubicParameterUnit : overlapBase) * finitePolynomialPullback (finiteHomogeneousCubic A) =
      infinityPolynomialPullback (infinityHomogeneousCubic A) := by
  change C (cubicParameterUnit : overlapBase) * finitePolynomialPullback (finiteEquation _ _ _ _ _ _ _) =
    infinityPolynomialPullback (infinityEquation _ _ _ _ _ _ _)
  rw [map_finiteEquation, map_infinityEquation, finitePolynomialPullback_parameter,
    infinityPolynomialPullback_parameter, finitePolynomialPullback_coefficients,
    infinityPolynomialPullback_coefficients, infinityPolynomialPullback_X, infinityPolynomialPullback_X,
    infinityPolynomialPullback_X, infinityPolynomialPullback_X, infinityPolynomialPullback_X,
    finitePolynomialPullback_X, finitePolynomialPullback_X, finitePolynomialPullback_X,
    finitePolynomialPullback_X, finitePolynomialPullback_X]
  simpa [finiteCoordinateScales] using
    equation_transition (A.map overlapCoefficients) (Units.map (C : overlapBase →+* polynomials overlapBase) cubicParameterUnit)
      (X 0) (X 1) (X 2) (X 3) (X 4)

#print axioms homogeneousCubic_transition

end

end MumfordUpstream.CubicAlgebraicEquations
