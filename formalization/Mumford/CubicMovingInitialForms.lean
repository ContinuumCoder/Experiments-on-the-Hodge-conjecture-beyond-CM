import Mumford.CubicMovingSingularities

/-! # The leading cubics along the two prescribed sections -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.CubicDivisorTransition

noncomputable section

/-- The coefficient of the first power of the line parameter in an affine plane factor. -/
def finiteLinearDirection {R : Type*} [CommRing R] (L : LinearCoefficients R) (p v : Fin 5 → R) : R :=
  L.eBase * v 0 + L.b * v 1 + L.f * v 2 + (L.x + L.xBase * p 0) * v 3 + L.xBase * v 0 * p 3

variable {K : Type*} [Field K]

private def lineCoordinate (p v : Fin 5 → K) (i : Fin 5) : K[X] := C (p i) + X * C (v i)

private def lineLinear (L : LinearCoefficients K) (p v : Fin 5 → K) : K[X] :=
  finiteLinear (L.map Polynomial.C) (lineCoordinate p v 0) 1 (lineCoordinate p v 1)
    (lineCoordinate p v 2) (lineCoordinate p v 3)

private def linearRemainder (L : LinearCoefficients K) (p v : Fin 5 → K) : K[X] :=
  C (finiteLinearDirection L p v) + X * C (L.xBase * v 0 * v 3)

private theorem lineLinear_eq (L : LinearCoefficients K) (p v : Fin 5 → K) :
    lineLinear L p v = C (finiteLinear L (p 0) 1 (p 1) (p 2) (p 3)) + X * linearRemainder L p v := by
  simp only [lineLinear, finiteLinear, lineCoordinate, linearRemainder, finiteLinearDirection,
    LinearCoefficients.map, map_add, map_mul, map_one]
  ring

private theorem lineLinear_eq_of_vanishes (L : LinearCoefficients K) (p v : Fin 5 → K)
    (h : finiteLinear L (p 0) 1 (p 1) (p 2) (p 3) = 0) :
    lineLinear L p v = X * linearRemainder L p v := by
  rw [lineLinear_eq, h, map_zero, zero_add]

/-- The actual affine cubic on a line through a chosen centre. -/
def equationAlongLine (A : CubicCoefficients K) (p v : Fin 5 → K) : K[X] :=
  finiteEquation (A.map Polynomial.C) (lineCoordinate p v 0) 1 (lineCoordinate p v 1)
    (lineCoordinate p v 2) (lineCoordinate p v 3) (lineCoordinate p v 4)

theorem equationAlongLine_eval (A : CubicCoefficients K) (p v : Fin 5 → K) (s : K) :
    (equationAlongLine A p v).eval s = finiteEquation A (p 0 + s * v 0) 1 (p 1 + s * v 1)
      (p 2 + s * v 2) (p 3 + s * v 3) (p 4 + s * v 4) := by
  change evalRingHom s _ = _
  rw [equationAlongLine, map_finiteEquation]
  have hc : (A.map Polynomial.C).map (evalRingHom s) = A := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map]
  rw [hc]
  simp [lineCoordinate]
  congr 1 <;> ring

private theorem equationAlongLine_eq (A : CubicCoefficients K) (p v : Fin 5 → K) :
    equationAlongLine A p v = (lineCoordinate p v 4) ^ 2 -
      C A.lambda * lineCoordinate p v 0 * lineCoordinate p v 1 * lineLinear A.u p v * lineLinear A.v p v -
      (C A.a5 + C A.a5Base * lineCoordinate p v 0) * lineLinear A.a6 p v * lineLinear A.j7 p v * lineLinear A.j8 p v := by
  simp only [equationAlongLine, finiteEquation, CubicCoefficients.map, one_mul, lineLinear]

private theorem fourth_dvd_of_eval_zero (P : K[X]) (c : K) (h : P.eval 0 = c) :
    X ^ 4 ∣ X ^ 3 * P - X ^ 3 * C c := by
  have he : X ∣ P - C c := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_C, h, sub_self]
  obtain ⟨q, hq⟩ := he
  refine ⟨q, ?_⟩
  rw [← mul_sub, hq, ← mul_assoc, ← pow_succ]

/-- At the first point the leading branch term is the product of the
linear increments of the three plane factors, with coefficient $-A_5(0)$. -/
theorem firstSection_initialCubic (C₀ : PlaneRows K) (lambdaValue : K) (v : Fin 5 → K) :
    let A := coefficients C₀ lambdaValue
    let c := -A.a5 * finiteLinearDirection A.a6 0 v * finiteLinearDirection A.j7 0 v * finiteLinearDirection A.j8 0 v
    X ^ 4 ∣ equationAlongLine A 0 v - (X * C (v 4)) ^ 2 - X ^ 3 * C c := by
  dsimp only
  let A := coefficients C₀ lambdaValue
  let c := -A.a5 * finiteLinearDirection A.a6 0 v * finiteLinearDirection A.j7 0 v * finiteLinearDirection A.j8 0 v
  let P := -(C A.a5 + C A.a5Base * X * C (v 0)) * linearRemainder A.a6 0 v *
    linearRemainder A.j7 0 v * linearRemainder A.j8 0 v
  let Q : K[X] := -C A.lambda * C (v 0) * C (v 1) * linearRemainder A.u 0 v * linearRemainder A.v 0 v
  have hu : finiteLinear A.u 0 1 0 0 0 = 0 := by simp [A, coefficients, finiteLinear, uCoefficients]
  have hv : finiteLinear A.v 0 1 0 0 0 = 0 := by simp [A, coefficients, finiteLinear, vCoefficients]
  have hl : finiteLinear A.a6 0 1 0 0 0 = 0 := by simp [A, coefficients, finiteLinear, a6Coefficients]
  have h₇ : finiteLinear A.j7 0 1 0 0 0 = 0 := by simp [A, coefficients, finiteLinear, jCoefficients]
  have h₈ : finiteLinear A.j8 0 1 0 0 0 = 0 := by simp [A, coefficients, finiteLinear, jCoefficients]
  have hP : P.eval 0 = c := by simp [P, c, linearRemainder]
  have he : equationAlongLine A 0 v - (X * C (v 4)) ^ 2 = X ^ 3 * P + X ^ 4 * Q := by
    rw [equationAlongLine_eq, lineLinear_eq_of_vanishes A.u 0 v hu, lineLinear_eq_of_vanishes A.v 0 v hv,
      lineLinear_eq_of_vanishes A.a6 0 v hl, lineLinear_eq_of_vanishes A.j7 0 v h₇,
      lineLinear_eq_of_vanishes A.j8 0 v h₈]
    simp only [P, Q, lineCoordinate, Pi.zero_apply, map_zero, zero_add]
    ring
  change X ^ 4 ∣ equationAlongLine A 0 v - (X * C (v 4)) ^ 2 - X ^ 3 * C c
  rw [he, add_sub_right_comm]
  exact dvd_add (fourth_dvd_of_eval_zero P c hP) (dvd_mul_right _ _)

/-- At the second point the leading branch term comes from the other
product and carries the coefficient $-\lambda h$. -/
theorem secondSection_initialCubic (C₀ : PlaneRows K) (lambdaValue h : K) (v : Fin 5 → K)
    (hc₀ : C₀.entries 0 2 ≠ 0) (hc₁ : C₀.entries 1 2 ≠ 0)
    (hroot : (coefficients C₀ lambdaValue).a5 + (coefficients C₀ lambdaValue).a5Base * h = 0) :
    let A := coefficients C₀ lambdaValue
    let p := secondSectionCoordinates h
    let c := -A.lambda * h * v 1 * finiteLinearDirection A.u p v * finiteLinearDirection A.v p v
    X ^ 4 ∣ equationAlongLine A p v - (X * C (v 4)) ^ 2 - X ^ 3 * C c := by
  dsimp only
  let A := coefficients C₀ lambdaValue
  let p := secondSectionCoordinates h
  let c := -A.lambda * h * v 1 * finiteLinearDirection A.u p v * finiteLinearDirection A.v p v
  let P := -C A.lambda * (C h + X * C (v 0)) * C (v 1) *
    linearRemainder A.u p v * linearRemainder A.v p v
  let Q := -C (A.a5Base * v 0) * linearRemainder A.a6 p v *
    linearRemainder A.j7 p v * linearRemainder A.j8 p v
  have hu₀ : finiteLinear A.u h 1 0 (-1) 1 = 0 :=
    (mul_eq_zero.mp ((u_at_secondSection C₀ lambdaValue h hc₀).trans hroot)).resolve_left hc₀
  have hu : finiteLinear A.u (p 0) 1 (p 1) (p 2) (p 3) = 0 := hu₀
  have hv : finiteLinear A.v (p 0) 1 (p 1) (p 2) (p 3) = 0 := by
    simp [A, p, secondSectionCoordinates, coefficients, finiteLinear, vCoefficients]
  have hl : finiteLinear A.a6 (p 0) 1 (p 1) (p 2) (p 3) = 0 := a6_at_secondSection C₀ h hc₁ hu₀
  have h₇ : finiteLinear A.j7 (p 0) 1 (p 1) (p 2) (p 3) = 0 := j_at_secondSection C₀ 2 h hu₀
  have h₈ : finiteLinear A.j8 (p 0) 1 (p 1) (p 2) (p 3) = 0 := j_at_secondSection C₀ 3 h hu₀
  have hA : C A.a5 + C A.a5Base * lineCoordinate p v 0 = X * C (A.a5Base * v 0) := by
    change C A.a5 + C A.a5Base * (C h + X * C (v 0)) = _
    rw [mul_add, ← add_assoc, ← map_mul, ← map_add, hroot, map_zero, zero_add, map_mul]
    ring
  have hP : P.eval 0 = c := by simp [P, c, linearRemainder]
  have he : equationAlongLine A p v - (X * C (v 4)) ^ 2 = X ^ 3 * P + X ^ 4 * Q := by
    rw [equationAlongLine_eq, lineLinear_eq_of_vanishes A.u p v hu, lineLinear_eq_of_vanishes A.v p v hv,
      lineLinear_eq_of_vanishes A.a6 p v hl, lineLinear_eq_of_vanishes A.j7 p v h₇,
      lineLinear_eq_of_vanishes A.j8 p v h₈, hA]
    simp [P, Q, lineCoordinate, p, secondSectionCoordinates]
    ring
  change X ^ 4 ∣ equationAlongLine A p v - (X * C (v 4)) ^ 2 - X ^ 3 * C c
  rw [he, add_sub_right_comm]
  exact dvd_add (fourth_dvd_of_eval_zero P c hP) (dvd_mul_right _ _)

#print axioms firstSection_initialCubic
#print axioms secondSection_initialCubic

end

end Mumford.CubicPlaneConfiguration
