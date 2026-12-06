import MumfordUpstream.CubicRelativeHomogeneousEquations
import MumfordUpstream.CubicAlgebraicDivisorCharts

/-! The relative cubic equations define degree-three forms on both actual projective charts. -/

namespace MumfordUpstream.CubicAlgebraicEquations

open MvPolynomial Mumford.CubicDivisorTransition
open CubicProjectiveBaseTransition

noncomputable section

variable {R : Type} [CommRing R]

private abbrev P := MvPolynomial (Fin 5) R

private theorem finiteLinear_homogeneous_relative (L : LinearCoefficients R) (h : R) :
    (finiteLinear (L.map (C : R →+* P (R := R))) (C h) (X 0) (X 1) (X 2) (X 3)).IsHomogeneous 1 :=
  ((((isHomogeneous_C (Fin 5) L.e).add
      ((isHomogeneous_C (Fin 5) L.eBase).mul (isHomogeneous_C (Fin 5) h))).mul (isHomogeneous_X R 0)).add
    ((isHomogeneous_C (Fin 5) L.b).mul (isHomogeneous_X R 1))).add
    ((isHomogeneous_C (Fin 5) L.f).mul (isHomogeneous_X R 2)) |>.add
    ((((isHomogeneous_C (Fin 5) L.x).add
       ((isHomogeneous_C (Fin 5) L.xBase).mul (isHomogeneous_C (Fin 5) h))).mul (isHomogeneous_X R 3)))

private theorem infinityLinear_homogeneous_relative (L : LinearCoefficients R) (k : R) :
    (infinityLinear (L.map (C : R →+* P (R := R))) (C k) (X 0) (X 1) (X 2) (X 3)).IsHomogeneous 1 :=
  (((((isHomogeneous_C (Fin 5) L.e).mul (isHomogeneous_C (Fin 5) k)).add
      (isHomogeneous_C (Fin 5) L.eBase)).mul (isHomogeneous_X R 0)).add
    ((isHomogeneous_C (Fin 5) L.b).mul (isHomogeneous_X R 1))).add
    ((isHomogeneous_C (Fin 5) L.f).mul (isHomogeneous_X R 2)) |>.add
    (((((isHomogeneous_C (Fin 5) L.x).mul (isHomogeneous_C (Fin 5) k)).add
       (isHomogeneous_C (Fin 5) L.xBase)).mul (isHomogeneous_X R 3)))

private theorem finiteEquation_homogeneous_relative (A : CubicCoefficients R) (h : R) :
    (finiteEquation (A.map (C : R →+* P (R := R))) (C h) (X 0) (X 1) (X 2) (X 3) (X 4)).IsHomogeneous 3 := by
  have h₀ := (isHomogeneous_X R (0 : Fin 5)).mul ((isHomogeneous_X R (4 : Fin 5)).pow 2)
  have h₁ := ((((isHomogeneous_C (Fin 5) A.lambda).mul (isHomogeneous_C (Fin 5) h)).mul
    (isHomogeneous_X R 1)).mul (finiteLinear_homogeneous_relative A.u h)).mul (finiteLinear_homogeneous_relative A.v h)
  have h₂ := ((((isHomogeneous_C (Fin 5) A.a5).add
    ((isHomogeneous_C (Fin 5) A.a5Base).mul (isHomogeneous_C (Fin 5) h))).mul
      (finiteLinear_homogeneous_relative A.a6 h)).mul (finiteLinear_homogeneous_relative A.j7 h)).mul (finiteLinear_homogeneous_relative A.j8 h)
  exact (h₀.sub h₁).sub h₂

private theorem infinityEquation_homogeneous_relative (A : CubicCoefficients R) (k : R) :
    (infinityEquation (A.map (C : R →+* P (R := R))) (C k) (X 0) (X 1) (X 2) (X 3) (X 4)).IsHomogeneous 3 := by
  have h₀ := (isHomogeneous_X R (0 : Fin 5)).mul ((isHomogeneous_X R (4 : Fin 5)).pow 2)
  have h₁ := (((isHomogeneous_C (Fin 5) A.lambda).mul (isHomogeneous_X R 1)).mul
    (infinityLinear_homogeneous_relative A.u k)).mul (infinityLinear_homogeneous_relative A.v k)
  have h₂ := (((((isHomogeneous_C (Fin 5) A.a5).mul (isHomogeneous_C (Fin 5) k)).add
    (isHomogeneous_C (Fin 5) A.a5Base)).mul (infinityLinear_homogeneous_relative A.a6 k)).mul
      (infinityLinear_homogeneous_relative A.j7 k)).mul (infinityLinear_homogeneous_relative A.j8 k)
  exact (h₀.sub h₁).sub h₂

def relativeChartCubicForm (A : CubicCoefficients R) (b : Bool) : gradedCoordinates (Polynomial R) 3 :=
  ⟨relativeChartCubic A b, by
    cases b
    · exact finiteEquation_homogeneous_relative (A.map Polynomial.C) Polynomial.X
    · exact infinityEquation_homogeneous_relative (A.map Polynomial.C) Polynomial.X⟩

#print axioms relativeChartCubicForm

end
end MumfordUpstream.CubicAlgebraicEquations
