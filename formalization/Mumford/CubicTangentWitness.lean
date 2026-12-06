import Mumford.CubicTangentPolynomialSpecialization
import Mumford.CubicMovingFrames
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharZero.Infinite

/-! A rational point certifies the strict resultant and nonzero
leading coefficient conditions at the marked cubic. -/

namespace Mumford.CubicPlaneConfiguration

open CubicDivisorTransition Polynomial

noncomputable section
set_option maxHeartbeats 1800000

variable (K : Type*) [Field K] [CharZero K]

private abbrev A : CubicCoefficients K := coefficients (witnessRows K) 8
private abbrev b : K := 1533/172
private abbrev f : K := 1/5 + b K * (19/30)
private abbrev x : K := b K
private abbrev z : K := b K

/-- The point cut out by the tangent direction with h=1, x=0 and
the remaining two direction parameters equal to one. Its coefficients
are rational functions of the cubic coefficients. -/
def tangentTestPoint (A₀ : CubicCoefficients K) : Fin 5 → K :=
  let u := tangentBaseF A₀ 1 0
  let d := tangentDirectionF A₀ 1 u 0 1
  let s := tangentThirdDisplacement A₀ 1 u 0 d 1 1
  ![1,s,u+s*d,s,s]

theorem tangentTestPoint_onCubic (A₀ : CubicCoefficients K) (ha : A₀.a6.f ≠ 0)
    (hb : tangentCoefficientA6 A₀ 1 (tangentBaseF A₀ 1 0) 0 ≠ 0)
    (hc : finiteEquation A₀ 1 0 1 (tangentDirectionF A₀ 1 (tangentBaseF A₀ 1 0) 0 1) 1 1 ≠ 0) :
    let v := tangentTestPoint K A₀
    finiteEquation A₀ (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0 := by
  let u := tangentBaseF A₀ 1 0
  let d := tangentDirectionF A₀ 1 u 0 1
  let s := tangentThirdDisplacement A₀ 1 u 0 d 1 1
  have hp := tangentBaseF_a6 A₀ 1 0 ha
  have ht := tangentDirectionF_tangent A₀ 1 u 0 1 ha hb
  change finiteEquation A₀ 1 1 s (u+s*d) s s = 0
  simpa only [mul_one,zero_add,s] using tangentThird_onCubic A₀ 1 u 0 d 1 1 hp ht hc

theorem tangentTestPoint_at_witness : tangentTestPoint K (A K) = (![1,b K,f K,x K,z K] : Fin 5 → K) := by
  funext i
  fin_cases i <;> norm_num [tangentTestPoint,tangentBaseF,tangentDirectionF,tangentThirdDisplacement,
    tangentCoefficientB,tangentCoefficientA6,tangentQuadratic,finiteDirection,finiteLinear,finiteEquation,
    coefficients,witnessRows,uCoefficients,vCoefficients,a6Coefficients,jCoefficients]

theorem witnessTangent_sample_onCubic : finiteEquation (A K) 1 1 (b K) (f K) (x K) (z K) = 0 := by
  norm_num [finiteEquation,finiteLinear,coefficients,witnessRows,uCoefficients,vCoefficients,
    a6Coefficients,jCoefficients]

private theorem witnessTangent_incidence :
    tangentIncidencePolynomial (A K) 1 (b K) (f K) (x K) =
      C (-(159432/1075 : K)) * (X * (X - C (7/13))) := by
  apply Polynomial.funext
  intro t
  rw [tangentIncidencePolynomial_eval]
  norm_num [tangentCoefficientB,tangentCoefficientA6,tangentBaseF,finiteLinear,coefficients,witnessRows,
    uCoefficients,vCoefficients,a6Coefficients,jCoefficients]
  ring

theorem witnessTangent_sample_leading :
    (tangentIncidencePolynomial (A K) 1 (b K) (f K) (x K)).coeff 2 ≠ 0 := by
  rw [witnessTangent_incidence,coeff_C_mul,coeff_X_mul]
  norm_num [coeff_sub,coeff_X,coeff_C]

private theorem resultant_split_quadratic_ne_zero (G : K[X]) (c t : K) (hc : c ≠ 0)
    (hG : G.natDegree ≤ 5) (h₀ : G.eval 0 ≠ 0) (ht : G.eval t ≠ 0) :
    (C c * (X * (X-C t))).resultant G 2 5 ≠ 0 := by
  have hX : (X : K[X]).natDegree = 1 := natDegree_X
  have hL : (X - C t).natDegree = 1 := natDegree_X_sub_C _
  have h := resultant_mul_left (X : K[X]) (X - C t) G 5 hG
  rw [hX,hL] at h
  have hx : (X : K[X]).resultant G 1 5 = G.eval 0 := by
    have hz := resultant_X_sub_C_left G 5 (0 : K) hG
    rwa [show C (0 : K) = 0 from C_0,sub_zero] at hz
  rw [resultant_C_mul_left,h,hx,resultant_X_sub_C_left G 5 t hG]
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero h₀ ht)

private theorem witnessTangent_evaluations (t : K) (ht : t = 0 ∨ t = 7/13) :
    (tangentBPolynomial (A K) 1 * tangentLeadingPolynomial (A K) 1 (b K) (f K) (x K) (z K)).eval t ≠ 0 := by
  rw [eval_mul,tangentBPolynomial_eval,tangentLeadingPolynomial_eval]
  apply mul_ne_zero
  · rcases ht with rfl | rfl <;>
      norm_num [tangentCoefficientA6,tangentBaseF,finiteLinear,coefficients,witnessRows,
        uCoefficients,vCoefficients,a6Coefficients,jCoefficients]
  · rcases ht with rfl | rfl <;>
      norm_num [tangentBaseF,finiteEquation,finiteLinear,coefficients,witnessRows,
        uCoefficients,vCoefficients,a6Coefficients,jCoefficients]

theorem witnessTangent_sample_resultant :
    (tangentIncidencePolynomial (A K) 1 (b K) (f K) (x K)).resultant
      (tangentBPolynomial (A K) 1 * tangentLeadingPolynomial (A K) 1 (b K) (f K) (x K) (z K)) 2 5 ≠ 0 := by
  rw [witnessTangent_incidence]
  exact resultant_split_quadratic_ne_zero K _ _ _ (by norm_num) (tangentProductPolynomial_degree _ _ _ _ _ _)
    (witnessTangent_evaluations K 0 (Or.inl rfl)) (witnessTangent_evaluations K _ (Or.inr rfl))

/-- The evaluations and denominators required for the one principal
open at the witness are all nonzero in characteristic zero. -/
theorem witnessTangent_testPoint_usable :
    let A₀ := A K
    let u := tangentBaseF A₀ 1 0
    let d := tangentDirectionF A₀ 1 u 0 1
    let v := tangentTestPoint K A₀
    A₀.a6.f ≠ 0 ∧ tangentCoefficientA6 A₀ 1 u 0 ≠ 0 ∧ finiteEquation A₀ 1 0 1 d 1 1 ≠ 0 ∧
      v 1 ≠ 0 ∧ v 4 ≠ 0 ∧ (tangentIncidencePolynomial A₀ (v 0) (v 1) (v 2) (v 3)).coeff 2 ≠ 0 ∧
      tangentResultantOver A₀ A₀.a6.f⁻¹ (v 0) (v 1) (v 2) (v 3) (v 4) ≠ 0 := by
  change (A K).a6.f ≠ 0 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [tangentTestPoint_at_witness]
  refine ⟨?_,?_,?_,by norm_num,by norm_num,witnessTangent_sample_leading K,?_⟩
  · norm_num [coefficients,witnessRows,a6Coefficients,uCoefficients]
  · norm_num [tangentCoefficientA6,tangentBaseF,finiteLinear,coefficients,witnessRows,uCoefficients,
      vCoefficients,a6Coefficients,jCoefficients]
  · norm_num [finiteEquation,finiteLinear,tangentDirectionF,tangentBaseF,tangentCoefficientA6,
      tangentCoefficientB,finiteDirection,coefficients,witnessRows,uCoefficients,vCoefficients,
      a6Coefficients,jCoefficients]
  · rw [tangentResultantOver_eq]
    exact witnessTangent_sample_resultant K

#print axioms witnessTangent_sample_onCubic
#print axioms witnessTangent_sample_resultant
#print axioms witnessTangent_testPoint_usable

end
end Mumford.CubicPlaneConfiguration
