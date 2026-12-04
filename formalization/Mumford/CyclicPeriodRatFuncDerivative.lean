import Mumford.CyclicPeriodPrimitiveDegree

/-! The native Kähler derivation of the rational function field converts
the exactness equation to its checked polynomial form. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped KaehlerDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- Differentiation in the base variable `t` via the native universal
Kähler derivation. -/
def ratFuncDerivative : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) :=
  (ratFuncDifferentialCoordinate ℂ).toLinearMap.compDer (KaehlerDifferential.D ℂ (RatFunc ℂ))

theorem ratFuncDerivative_X : ratFuncDerivative (algebraMap ℂ[X] (RatFunc ℂ) X) = 1 :=
  ratFuncDifferentialCoordinate_dt ℂ

theorem ratFuncDerivative_polynomial (P : ℂ[X]) :
    ratFuncDerivative (algebraMap ℂ[X] (RatFunc ℂ) P) =
      algebraMap ℂ[X] (RatFunc ℂ) P.derivative := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,derivative_add,map_add,hP,hQ]
  | monomial n c =>
    have hc : ratFuncDerivative (algebraMap ℂ[X] (RatFunc ℂ) (C c)) = 0 := by
      change ratFuncDerivative (algebraMap ℂ[X] (RatFunc ℂ) (algebraMap ℂ ℂ[X] c)) = 0
      rw [← IsScalarTower.algebraMap_apply,Derivation.map_algebraMap]
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,ratFuncDerivative.leibniz,
      derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,derivative_X,mul_one,map_mul]
    simp only [hc,ratFuncDerivative.leibniz_pow,ratFuncDerivative_X,smul_eq_mul,nsmul_eq_mul,
      mul_zero,add_zero,mul_one,map_mul,map_pow,map_natCast]

theorem ratFuncDerivative_fraction (N Q : ℂ[X]) :
    ratFuncDerivative (algebraMap ℂ[X] (RatFunc ℂ) N / algebraMap ℂ[X] (RatFunc ℂ) Q) =
      algebraMap ℂ[X] (RatFunc ℂ) (N.derivative*Q - N*Q.derivative) /
        (algebraMap ℂ[X] (RatFunc ℂ) Q)^2 := by
  rw [ratFuncDerivative.leibniz_div,ratFuncDerivative_polynomial,ratFuncDerivative_polynomial]
  simp only [smul_eq_mul,map_sub,map_mul,div_eq_mul_inv,inv_pow]
  ring

/-- The equation in the actual rational differential field implies the
cleared equation on its reduced, monic numerator and denominator pair. -/
theorem clearedPeriodEquation_of_ratFunc_equation (b : CoverType) (p : IncidenceIndex → ℂ)
    (v : IncidenceIndex → ℂ) (c : ℂ) (f : RatFunc ℂ)
    (he : ratFuncDerivative f -
      (algebraMap ℂ[X] (RatFunc ℂ) (periodLogDerivativePolynomial b p) /
        algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p)) * f =
      algebraMap ℂ[X] (RatFunc ℂ) (periodVelocityPolynomial b p v) /
        algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p) - algebraMap ℂ (RatFunc ℂ) c) :
    clearedPeriodEquation b p v c f.num f.denom := by
  let e := algebraMap ℂ[X] (RatFunc ℂ)
  let N := f.num
  let Q := f.denom
  let D := markedDivisorPolynomial p
  let L := periodLogDerivativePolynomial b p
  let V := periodVelocityPolynomial b p v
  have hQ : e Q ≠ 0 := fun h => RatFunc.denom_ne_zero f
    (RatFunc.algebraMap_injective ℂ (h.trans (map_zero e).symm))
  have hD : e D ≠ 0 := fun h => (markedDivisorPolynomial_monic p).ne_zero
    (RatFunc.algebraMap_injective ℂ (h.trans (map_zero e).symm))
  rw [← RatFunc.num_div_denom f,ratFuncDerivative_fraction] at he
  change e (N.derivative*Q - N*Q.derivative) / (e Q)^2 - (e L / e D)*(e N/e Q) =
    e V/e D - algebraMap ℂ (RatFunc ℂ) c at he
  have hc : algebraMap ℂ (RatFunc ℂ) c = e (C c) :=
    IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) c
  rw [hc] at he
  field_simp [hQ,hD] at he
  unfold clearedPeriodEquation
  apply RatFunc.algebraMap_injective ℂ
  change e ((N.derivative*Q - N*Q.derivative)*D-L*N*Q) = e ((V-C c*D)*Q^2)
  simp only [map_sub,map_mul,map_pow] at he ⊢
  linear_combination he

theorem ratFuncPeriodExact_fixed_slice_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) (f : RatFunc ℂ)
    (he : ratFuncDerivative f -
      (algebraMap ℂ[X] (RatFunc ℂ) (periodLogDerivativePolynomial b p) /
        algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p)) * f =
      algebraMap ℂ[X] (RatFunc ℂ) (periodVelocityPolynomial b p v) /
        algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p) - algebraMap ℂ (RatFunc ℂ) c)
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 :=
  clearedPeriodEquation_velocity_fixed_slice_zero b p hp v c f.num f.denom (RatFunc.monic_denom f)
    (RatFunc.isCoprime_num_denom f) (clearedPeriodEquation_of_ratFunc_equation b p v c f he) hFix

#print axioms ratFuncDerivative_polynomial
#print axioms clearedPeriodEquation_of_ratFunc_equation
#print axioms ratFuncPeriodExact_fixed_slice_zero

end

end Mumford.CyclicPeriodField
