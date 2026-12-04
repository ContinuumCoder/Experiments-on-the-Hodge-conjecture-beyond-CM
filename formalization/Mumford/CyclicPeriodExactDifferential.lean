import Mumford.CyclicPeriodRatFuncDerivative
import Mumford.CyclicPeriodCoverLogDerivative
import Mumford.CyclicPeriodNormalizedDifferential

/-! In the actual Kummer function field, differentiating the reciprocal
primitive produces the rational operator whose kernel was checked. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped KaehlerDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (b : CoverType) (p : IncidenceIndex → ℂ)
variable [Fact (Irreducible (coverPolynomial b p))]

def curveFieldDerivative : Derivation ℂ (CurveField b p) (CurveField b p) :=
  (curveDifferentialCoordinate b p).toLinearMap.compDer (KaehlerDifferential.D ℂ (CurveField b p))

theorem curveFieldDerivative_algebraMap (f : RatFunc ℂ) :
    curveFieldDerivative b p (algebraMap (RatFunc ℂ) (CurveField b p) f) =
      algebraMap (RatFunc ℂ) (CurveField b p) (ratFuncDerivative f) :=
  curveDifferentialCoordinate_D_algebraMap b p f

/-- The derivative of the actual Kummer generator is `y` times the
weighted logarithmic derivative of its branch equation. -/
theorem curveFieldDerivative_coveringCoordinate (hp : Function.Injective p) :
    curveFieldDerivative b p (coveringCoordinate b p) =
      (algebraMap ℂ[X] (CurveField b p) (periodLogDerivativePolynomial b p) /
        algebraMap ℂ[X] (CurveField b p) (markedDivisorPolynomial p)) * coveringCoordinate b p := by
  let A := CurveField b p
  let e := algebraMap ℂ[X] A
  let y := coveringCoordinate b p
  let F := coverBranchPolynomial b p
  let D := e (markedDivisorPolynomial p)
  let L := e (periodLogDerivativePolynomial b p)
  let n := b.coverDegree
  let a : A := (n : A) * y^(n-1)
  have hY := coveringCoordinate_ne_zero b p
  have hYpower : y^n = e F := by
    change coveringCoordinate b p ^ b.coverDegree = _
    rw [coveringCoordinate_pow,IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) A]
  have hN : (n : A) ≠ 0 := by
    have hc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.coverDegree_ne_zero
    have hm : algebraMap ℂ A (n : ℂ) ≠ 0 := fun h => hc ((algebraMap ℂ A).injective
      (h.trans (map_zero _).symm))
    simpa only [map_natCast] using hm
  have ha : a ≠ 0 := mul_ne_zero hN (pow_ne_zero _ hY)
  have hD : D ≠ 0 := by
    intro h
    apply (markedDivisorPolynomial_monic p).ne_zero
    apply RatFunc.algebraMap_injective ℂ
    apply (algebraMap (RatFunc ℂ) A).injective
    rw [← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) A, map_zero, map_zero]
    exact h
  have hPow : a * curveFieldDerivative b p y = e F.derivative := by
    have h := congrArg (curveFieldDerivative b p) hYpower
    change curveFieldDerivative b p (y^n) = curveFieldDerivative b p (e F) at h
    rw [IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) A,curveFieldDerivative_algebraMap,
      ratFuncDerivative_polynomial,←IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) A] at h
    simpa only [(curveFieldDerivative b p).leibniz_pow,nsmul_eq_mul,smul_eq_mul,a,mul_assoc] using h
  have hLog : e F.derivative * D = (n : A) * L * e F := by
    have h := congrArg e (coverBranchPolynomial_derivative_identity b p hp)
    change e (F.derivative * markedDivisorPolynomial p) =
      e (C (n : ℂ) * periodLogDerivativePolynomial b p * F) at h
    have hCast : e (C (n : ℂ)) = (n : A) := by
      change e ((n : ℂ[X])) = _
      exact map_natCast e n
    simpa only [map_mul,hCast,D,L] using h
  have hFac : y^(n-1)*y = e F := by
    rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.coverDegree_ne_zero),hYpower]
  change curveFieldDerivative b p y = (L/D)*y
  apply mul_left_cancel₀ ha
  rw [hPow]
  apply mul_right_cancel₀ hD
  calc
    e F.derivative * D = (n : A) * L * e F := hLog
    _ = a * (L*y) := by rw [← hFac]; dsimp only [a]; ring
    _ = a*((L/D)*y)*D := by
      calc
        a*(L*y) = a*(((L/D)*D)*y) := by rw [div_mul_cancel₀ _ hD]
        _ = _ := by ring

def reciprocalPrimitive (f : RatFunc ℂ) : CurveField b p :=
  algebraMap (RatFunc ℂ) (CurveField b p) f / coveringCoordinate b p

def ratFuncLogConnection (f : RatFunc ℂ) : RatFunc ℂ :=
  ratFuncDerivative f - (algebraMap ℂ[X] (RatFunc ℂ) (periodLogDerivativePolynomial b p) /
    algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p)) * f

set_option backward.isDefEq.respectTransparency true in
/-- Exact Kähler differential of the actual meromorphic reciprocal
primitive, with all coefficient operations in their native fields. -/
theorem differential_reciprocalPrimitive (hp : Function.Injective p) (f : RatFunc ℂ) :
    KaehlerDifferential.D ℂ (CurveField b p) (reciprocalPrimitive b p f) =
      normalizedDifferential b p 1 (ratFuncLogConnection b p f) := by
  apply (curveDifferentialCoordinate b p).injective
  change curveFieldDerivative b p (reciprocalPrimitive b p f) = _
  rw [reciprocalPrimitive,normalizedDifferential,map_smul,curveDifferentialCoordinate_dt,pow_one,
    smul_eq_mul,mul_one,(curveFieldDerivative b p).leibniz_div,curveFieldDerivative_algebraMap,
    curveFieldDerivative_coveringCoordinate b p hp,ratFuncLogConnection]
  let ι := algebraMap (RatFunc ℂ) (CurveField b p)
  have hι (q : ℂ[X]) : ι (algebraMap ℂ[X] (RatFunc ℂ) q) =
      algebraMap ℂ[X] (CurveField b p) q :=
    (IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (CurveField b p) q).symm
  dsimp only [ι] at hι
  simp only [smul_eq_mul, (algebraMap (RatFunc ℂ) (CurveField b p)).map_sub,
    (algebraMap (RatFunc ℂ) (CurveField b p)).map_mul,
    map_div₀ (algebraMap (RatFunc ℂ) (CurveField b p)), hι]
  field_simp [coveringCoordinate_ne_zero b p] <;> ring

def branchVelocityCoefficient (v : IncidenceIndex → ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (periodVelocityPolynomial b p v) /
    algebraMap ℂ[X] (RatFunc ℂ) (markedDivisorPolynomial p)

/-- In the actual differential module, a tangent on the normalized
configuration slice cannot be a holomorphic line plus an exact
reciprocal primitive unless the tangent is zero. -/
theorem exact_velocity_differential_fixed_slice_zero (hp : Function.Injective p)
    (v : IncidenceIndex → ℂ) (c : ℂ) (f : RatFunc ℂ)
    (hEq : normalizedDifferential b p 1 (branchVelocityCoefficient b p v) =
      normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c) +
      KaehlerDifferential.D ℂ (CurveField b p) (reciprocalPrimitive b p f))
    (hFix : ∀ j : Fin 3, v (fixedBranchIndex j) = 0) : v = 0 := by
  rw [differential_reciprocalPrimitive b p hp] at hEq
  have hAdd : normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c + ratFuncLogConnection b p f) =
      normalizedDifferential b p 1 (algebraMap ℂ (RatFunc ℂ) c) +
      normalizedDifferential b p 1 (ratFuncLogConnection b p f) := by
    simp only [normalizedDifferential,map_add,add_div,add_smul]
  rw [← hAdd] at hEq
  have hR := normalizedDifferential_injective b p 1 hEq
  apply ratFuncPeriodExact_fixed_slice_zero b p hp v c f _ hFix
  change ratFuncLogConnection b p f = branchVelocityCoefficient b p v - algebraMap ℂ (RatFunc ℂ) c
  exact (eq_sub_iff_add_eq).mpr (by rw [add_comm,←hR])

#print axioms curveFieldDerivative_coveringCoordinate
#print axioms differential_reciprocalPrimitive
#print axioms exact_velocity_differential_fixed_slice_zero

end

end Mumford.CyclicPeriodField
