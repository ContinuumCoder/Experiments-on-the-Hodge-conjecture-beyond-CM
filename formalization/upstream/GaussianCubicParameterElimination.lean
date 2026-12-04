import MumfordUpstream.GaussianMarkedAlgebraicCubicChart

/-! The auxiliary cubic parameter is a regular function of the five
remaining coordinates on the marked chart. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition Mumford.GaussianCubicInfinityChart

noncomputable section

set_option maxHeartbeats 420000

variable (p : IncidenceIndex → ℂ)

private abbrev P := MvPolynomial (Fin 6) ℂ
private abbrev S := AlgebraicCubicChartRing p
private abbrev U := MarkedAlgebraicCubicChartRing p
private abbrev J := Ideal.Quotient.mkₐ ℂ (Ideal.span {algebraicCubicChartEquation p})
private abbrev loc := Algebra.algHom ℂ (S p) (U p)

private def planeCoordinateVector : Fin 4 → P :=
  let A := variableCoefficients p
  ![MvPolynomial.X 3 - 1, MvPolynomial.X 1,
    infinityLinear A.u (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3),
    infinityLinear A.v (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)]

def cubicParameterCoefficient : P :=
  planeCoordinateVector p 1 * planeCoordinateVector p 2 * planeCoordinateVector p 3

def cubicParameterNumerator : P :=
  let A := variableCoefficients p
  let k : P := MvPolynomial.X 0
  let b : P := MvPolynomial.X 1
  let f : P := MvPolynomial.X 2
  let s : P := MvPolynomial.X 3
  MvPolynomial.X 4 ^ 2 - (A.a5 * k + A.a5Base) * infinityLinear A.a6 k 1 b f s *
    infinityLinear A.j7 k 1 b f s * infinityLinear A.j8 k 1 b f s

theorem cubicChartEquation_parameter :
    algebraicCubicChartEquation p =
      cubicParameterNumerator p - MvPolynomial.X 5 * cubicParameterCoefficient p := by
  simp only [algebraicCubicChartEquation, infinityEquation, cubicParameterNumerator,
    cubicParameterCoefficient, planeCoordinateVector, Matrix.cons_val, one_mul]
  change _ - MvPolynomial.X 5 * _ * _ * _ - _ = _
  ring

theorem cubicChartEquation_update_parameter {A : Type*} [CommRing A] [Algebra ℂ A]
    (a : Fin 6 → A) (d : A) :
    MvPolynomial.aeval (Function.update a 5 (a 5 + d)) (algebraicCubicChartEquation p) =
      MvPolynomial.aeval a (algebraicCubicChartEquation p) -
        d * MvPolynomial.aeval a (cubicParameterCoefficient p) := by
  rw [cubicChartEquation_parameter]
  simp only [cubicParameterNumerator, cubicParameterCoefficient, planeCoordinateVector,
    infinityLinear, variableCoefficients, CubicCoefficients.map, LinearCoefficients.map,
    Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
    AlgHom.commutes, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
    Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5)]
  ring

private theorem eval_planeCoordinateVector (a : Fin 6 → ℂ) (j : Fin 4) :
    MvPolynomial.aeval a (planeCoordinateVector p j) =
      infinityIncidence (branchPlaneRows p) (a 0) (a 1) (a 2) (a 3) j := by
  let F : P →ₐ[ℂ] ℂ := MvPolynomial.aeval a
  have hC : (variableCoefficients p).map F.toRingHom = coefficients (branchPlaneRows p) (a 5) :=
    eval_variableCoefficients p a
  have hL (L : LinearCoefficients P) : F (infinityLinear L
      (MvPolynomial.X 0) 1 (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      infinityLinear (L.map F.toRingHom) (a 0) 1 (a 1) (a 2) (a 3) := by
    simp only [infinityLinear, LinearCoefficients.map, AlgHom.toRingHom_eq_coe,
      map_add, map_mul, map_one, F, MvPolynomial.aeval_X]
    rfl
  fin_cases j
  · simp [planeCoordinateVector, infinityIncidence]
  · simp [planeCoordinateVector, infinityIncidence]
  · change F (infinityLinear (variableCoefficients p).u _ _ _ _ _) = _
    have h := hL (variableCoefficients p).u
    change _ = infinityLinear ((variableCoefficients p).map F.toRingHom).u (a 0) 1 (a 1) (a 2) (a 3) at h
    rw [hC] at h
    exact h
  · change F (infinityLinear (variableCoefficients p).v _ _ _ _ _) = _
    have h := hL (variableCoefficients p).v
    change _ = infinityLinear ((variableCoefficients p).map F.toRingHom).v (a 0) 1 (a 1) (a 2) (a 3) at h
    rw [hC] at h
    exact h

theorem markedCubicChart_finiteType : Algebra.FiniteType ℂ (U p) := by
  let : Algebra.FiniteType ℂ (S p) := Algebra.FiniteType.of_surjective (J p)
    Ideal.Quotient.mk_surjective
  infer_instance

/-- The coefficient of the parameter is a unit on the precise marked
cubic chart: it is the product of the last three first-incidence forms. -/
theorem cubicParameterCoefficient_isUnit (hp : Function.Injective p) :
    IsUnit (loc p (J p (cubicParameterCoefficient p))) := by
  let : Algebra.FiniteType ℂ (U p) := markedCubicChart_finiteType p
  apply MumfordUpstream.ComplexCharacterDetection.isUnit_of_all_algebraHom_nonzero (K := ℂ)
  intro χ
  let θ := χ.comp (loc p)
  let a (j : Fin 6) := θ (J p (MvPolynomial.X j))
  let v := infinityIncidence (branchPlaneRows p) (a 0) (a 1) (a 2) (a 3)
  have he : θ.comp (J p) = MvPolynomial.aeval a :=
    MvPolynomial.algHom_ext fun j => (MvPolynomial.aeval_X a j).symm
  change (θ.comp (J p)) (cubicParameterCoefficient p) ≠ 0
  rw [he, cubicParameterCoefficient, map_mul, map_mul]
  have hm := markedCubicCharacter_nonvanishing p χ
  change (∀ j, (Lagrange.interpolate Finset.univ (p ∘ Sum.inl) v).eval (p j) ≠ 0) ∧ _ at hm
  have hv (j : Fin 4) : MvPolynomial.aeval a (planeCoordinateVector p j) ≠ 0 := by
    rw [eval_planeCoordinateVector]
    change v j ≠ 0
    have h := hm.1 (.inl j)
    rw [branchInterpolation_at_first_points p hp] at h
    exact h
  exact mul_ne_zero (mul_ne_zero (hv 1) (hv 2)) (hv 3)

/-- The marked cubic chart solves for the auxiliary parameter using
regular functions on this chart. -/
theorem markedCubic_parameter_elimination (hp : Function.Injective p) :
    loc p (J p (MvPolynomial.X 5)) =
      loc p (J p (cubicParameterNumerator p)) *
        ↑(cubicParameterCoefficient_isUnit p hp).unit⁻¹ := by
  let f := (loc p).comp (J p)
  have hEq : f (algebraicCubicChartEquation p) = 0 := by
    change loc p (J p (algebraicCubicChartEquation p)) = 0
    rw [show J p (algebraicCubicChartEquation p) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]
  have hLinear : f (cubicParameterNumerator p) = f (MvPolynomial.X 5) * f (cubicParameterCoefficient p) := by
    have h := (congrArg f (cubicChartEquation_parameter p)).symm.trans hEq
    simpa only [map_sub, map_mul, sub_eq_zero] using h
  change f (MvPolynomial.X 5) = f (cubicParameterNumerator p) *
    ↑(cubicParameterCoefficient_isUnit p hp).unit⁻¹
  rw [hLinear, mul_assoc]
  have hInv : f (cubicParameterCoefficient p) * (↑(cubicParameterCoefficient_isUnit p hp).unit⁻¹ : U p) = 1 :=
    (cubicParameterCoefficient_isUnit p hp).mul_val_inv
  rw [hInv, mul_one]

#print axioms cubicParameterCoefficient_isUnit
#print axioms markedCubic_parameter_elimination

end

end MumfordUpstream.GaussianCompactCubicChart
