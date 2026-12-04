import Mumford.CyclicPeriodField
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The covering equation in the reciprocal coordinate, with its nonzero value at infinity. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic
open scoped RatFunc

noncomputable section

set_option maxHeartbeats 800000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

/-- The same branch factors written in the reciprocal base coordinate. -/
def coverReciprocalPolynomial : ℂ[X] :=
  (∏ i : Fin 4, (1 - C (p (.inl i)) * X)) ^ b.firstExponent *
    ∏ i : Fin 4, (1 - C (p (.inr i)) * X)

theorem coverReciprocalPolynomial_eval_zero : (coverReciprocalPolynomial b p).eval 0 = 1 := by
  simp [coverReciprocalPolynomial, Polynomial.eval_prod]

private theorem reciprocalFactors (q : Fin 4 → ℂ) :
    aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (∏ i : Fin 4, (1 - C (q i) * X)) =
      algebraMap ℂ[X] (RatFunc ℂ) (∏ i : Fin 4, (X - C (q i))) / (RatFunc.X : RatFunc ℂ)^4 := by
  rw [map_prod, map_prod]
  simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [← show (∏ _ : Fin 4, (RatFunc.X : RatFunc ℂ)) = RatFunc.X^4 by simp,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [RatFunc.X_ne_zero]
  rfl

/-- Substituting the inverse parameter divides the finite branch equation
by the full covering-coordinate transition power. -/
theorem coverReciprocalPolynomial_aeval_inv_X :
    aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (coverReciprocalPolynomial b p) =
      algebraMap ℂ[X] (RatFunc ℂ) (coverBranchPolynomial b p) /
        (RatFunc.X : RatFunc ℂ)^(2 * b.coverDegree) := by
  unfold coverReciprocalPolynomial coverBranchPolynomial firstBranchPolynomial lastBranchPolynomial
  rw [map_mul, map_pow, reciprocalFactors, reciprocalFactors, div_pow, div_mul_div_comm,
    ← map_pow, ← map_mul, ← pow_mul, ← pow_add]
  congr 2
  cases b <;> decide

variable [Fact (Irreducible (coverPolynomial b p))]

/-- The reciprocal covering coordinate is the old coordinate divided by
the square of the finite base parameter. -/
def reciprocalCoveringCoordinate : CurveField b p :=
  coveringCoordinate b p / ((algebraMap (RatFunc ℂ) (CurveField b p)) RatFunc.X)^2

theorem reciprocalCoveringCoordinate_pow :
    reciprocalCoveringCoordinate b p ^ b.coverDegree =
      (algebraMap (RatFunc ℂ) (CurveField b p))
        (aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (coverReciprocalPolynomial b p)) := by
  rw [reciprocalCoveringCoordinate, div_pow, coveringCoordinate_pow,
    coverReciprocalPolynomial_aeval_inv_X, ← pow_mul, map_div₀, map_pow]

#print axioms coverReciprocalPolynomial_aeval_inv_X
#print axioms reciprocalCoveringCoordinate_pow
#print axioms coverReciprocalPolynomial_eval_zero

end

end Mumford.CyclicPeriodField
