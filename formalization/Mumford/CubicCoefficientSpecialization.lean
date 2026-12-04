import Mumford.CubicMovingQuartic

/-! # Specializing the Taylor coefficients of the two moving cubic charts -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.CubicDivisorTransition

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private def line (p v : Fin 5 → R) (j : Fin 5) : R[X] := C (p j) + X * C (v j)

/-- The line polynomial is defined over the coordinate ring of a parameter chart. -/
def linePolynomial (A : CubicCoefficients R) (p v : Fin 5 → R) : R[X] :=
  finiteEquation (A.map C) (line p v 0) 1 (line p v 1) (line p v 2) (line p v 3) (line p v 4)

theorem linePolynomial_map (i : R →+* S) (A : CubicCoefficients R) (p v : Fin 5 → R) :
    (linePolynomial A p v).map i = linePolynomial (A.map i) (i ∘ p) (i ∘ v) := by
  change Polynomial.mapRingHom i (linePolynomial A p v) = _
  rw [linePolynomial, map_finiteEquation, linePolynomial]
  have hA : (A.map Polynomial.C).map (Polynomial.mapRingHom i) = (A.map i).map Polynomial.C := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  rw [hA]
  simp [line, Function.comp_apply]

/-- Specialization commutes with taking the fourth coefficient, as with every Taylor coefficient. -/
theorem lineCoefficient_map (i : R →+* S) (A : CubicCoefficients R) (p v : Fin 5 → R) (n : ℕ) :
    i ((linePolynomial A p v).coeff n) = (linePolynomial (A.map i) (i ∘ p) (i ∘ v)).coeff n := by
  rw [← coeff_map, linePolynomial_map]

variable {K : Type*} [Field K] [CharZero K]

theorem linePolynomial_eq_equationAlongLine (A : CubicCoefficients K) (p v : Fin 5 → K) :
    linePolynomial A p v = equationAlongLine A p v := rfl

theorem lineCoefficient_eq_firstSectionQuartic (C₀ : PlaneRows K) (lambdaValue : K) (d : Mumford.Cubic.Direction K) :
    (linePolynomial (coefficients C₀ lambdaValue) 0 (branchDirection d)).coeff 4 =
      firstSectionQuartic C₀ lambdaValue d := rfl

theorem lineCoefficient_eq_secondSectionQuartic (C₀ : PlaneRows K) (lambdaValue h : K) (d : Mumford.Cubic.Direction K) :
    (linePolynomial (coefficients C₀ lambdaValue) (secondSectionCoordinates h) (branchDirection d)).coeff 4 =
      secondSectionQuartic C₀ lambdaValue h d := rfl

#print axioms lineCoefficient_map
#print axioms lineCoefficient_eq_firstSectionQuartic
#print axioms lineCoefficient_eq_secondSectionQuartic

end

end Mumford.CubicPlaneConfiguration
