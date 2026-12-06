import Mumford.CubicTangentThirdIntersection
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree

/-! A principal open covered by the third-point construction from the
line on the cubic. All defining tests are polynomial in the target
coordinates after inversion of the single scalar `a₆.f`. -/

namespace Mumford.CubicDivisorTransition

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

private def baseLinePolynomial (A : CubicCoefficients K) (h : K) : K[X] :=
  -C A.a6.f⁻¹ * finiteLinear (A.a6.map C) (C h) 1 0 0 X

private theorem baseLinePolynomial_eval (A : CubicCoefficients K) (h t : K) :
    (baseLinePolynomial A h).eval t = tangentBaseF A h t := by
  simp only [baseLinePolynomial,finiteLinear,LinearCoefficients.map,eval_add,eval_mul,eval_neg,
    eval_X,eval_C,eval_one,eval_zero,tangentBaseF,div_eq_mul_inv]
  ring

/-- The second coefficient of the tangent hyperplane as the point
varies along the original line. -/
def tangentBPolynomial (A : CubicCoefficients K) (h : K) : K[X] :=
  (C A.a5 + C A.a5Base * C h) *
    finiteLinear (A.j7.map C) (C h) 1 0 (baseLinePolynomial A h) X *
    finiteLinear (A.j8.map C) (C h) 1 0 (baseLinePolynomial A h) X

/-- The equation that puts the target point in the tangent hyperplane. -/
def tangentIncidencePolynomial (A : CubicCoefficients K) (h b f x : K) : K[X] :=
  C A.lambda * C h *
    finiteLinear (A.u.map C) (C h) 1 0 (baseLinePolynomial A h) X *
    finiteLinear (A.v.map C) (C h) 1 0 (baseLinePolynomial A h) X * C b +
  tangentBPolynomial A h * C (finiteLinear A.a6 h 1 b f x)

/-- The homogeneous cubic coefficient of the line to a target point. -/
def tangentLeadingPolynomial (A : CubicCoefficients K) (h b f x z : K) : K[X] :=
  finiteEquation (A.map C) (C h) 0 (C b) (C f - baseLinePolynomial A h) (C x - X) (C z)

theorem tangentBPolynomial_eval (A : CubicCoefficients K) (h t : K) :
    (tangentBPolynomial A h).eval t = tangentCoefficientA6 A h (tangentBaseF A h t) t := by
  simp only [tangentBPolynomial,tangentCoefficientA6,finiteLinear,LinearCoefficients.map,eval_mul,eval_add,
    eval_C,eval_one,eval_zero,eval_X,baseLinePolynomial_eval]

theorem tangentIncidencePolynomial_eval (A : CubicCoefficients K) (h b f x t : K) :
    (tangentIncidencePolynomial A h b f x).eval t =
      tangentCoefficientB A h (tangentBaseF A h t) t * b +
        tangentCoefficientA6 A h (tangentBaseF A h t) t * finiteLinear A.a6 h 1 b f x := by
  simp only [tangentIncidencePolynomial,tangentBPolynomial_eval,tangentCoefficientB,finiteLinear,
    LinearCoefficients.map,eval_add,eval_mul,eval_C,eval_zero,eval_one,eval_X,baseLinePolynomial_eval]

theorem tangentLeadingPolynomial_eval (A : CubicCoefficients K) (h b f x z t : K) :
    (tangentLeadingPolynomial A h b f x z).eval t =
      finiteEquation A h 0 b (f-tangentBaseF A h t) (x-t) z := by
  change (evalRingHom t) (finiteEquation (A.map C) _ _ _ _ _ _) = _
  rw [map_finiteEquation]
  have hC (a : K) : (evalRingHom t) (C a) = a := eval_C
  have hL (L : LinearCoefficients K) : (L.map (C : K →+* K[X])).map (evalRingHom t) = L := by
    cases L
    simp only [LinearCoefficients.map,hC]
  have hA : (A.map (C : K →+* K[X])).map (evalRingHom t) = A := by
    cases A
    simp only [CubicCoefficients.map,hL,hC]
  change finiteEquation ((A.map (C : K →+* K[X])).map (evalRingHom t)) ((C h).eval t)
    ((0 : K[X]).eval t) ((C b).eval t) ((C f - baseLinePolynomial A h).eval t) ((C x - X).eval t)
    ((C z).eval t) = _
  simp only [hA,eval_C,eval_zero,eval_sub,eval_X,baseLinePolynomial_eval]

theorem tangentIncidencePolynomial_degree (A : CubicCoefficients K) (h b f x : K) :
    (tangentIncidencePolynomial A h b f x).natDegree ≤ 2 := by
  simp only [tangentIncidencePolynomial,tangentBPolynomial,baseLinePolynomial,finiteLinear,LinearCoefficients.map]
  compute_degree!

theorem tangentProductPolynomial_degree (A : CubicCoefficients K) (h b f x z : K) :
    (tangentBPolynomial A h * tangentLeadingPolynomial A h b f x z).natDegree ≤ 5 := by
  simp only [tangentBPolynomial,tangentLeadingPolynomial,baseLinePolynomial,finiteEquation,finiteLinear,
    CubicCoefficients.map,LinearCoefficients.map]
  compute_degree!

/-- A resultant certificate ensures that every root of the incidence
equation leads to a usable tangent line. -/
theorem exists_tangentThirdParameters [IsAlgClosed K] (A : CubicCoefficients K) (h b f x z : K)
    (ha : A.a6.f ≠ 0) (hb : b ≠ 0) (heq : finiteEquation A h 1 b f x z = 0)
    (hn : (tangentIncidencePolynomial A h b f x).coeff 2 ≠ 0)
    (hr : (tangentIncidencePolynomial A h b f x).resultant
      (tangentBPolynomial A h * tangentLeadingPolynomial A h b f x z) 2 5 ≠ 0) :
    ∃ t r s : K,
      let u := tangentBaseF A h t
      let d := tangentDirectionF A h u t r
      let k := tangentThirdDisplacement A h u t d r s
      tangentCoefficientA6 A h u t ≠ 0 ∧ finiteEquation A h 0 1 d r s ≠ 0 ∧
        k = b ∧ u+k*d = f ∧ t+k*r = x ∧ k*s = z := by
  let P := tangentIncidencePolynomial A h b f x
  let G := tangentBPolynomial A h * tangentLeadingPolynomial A h b f x z
  have hP : P.natDegree ≤ 2 := tangentIncidencePolynomial_degree A h b f x
  have hG : G.natDegree ≤ 5 := tangentProductPolynomial_degree A h b f x z
  have hd : P.degree ≠ 0 := by
    have h₂ : 2 ≤ P.natDegree := le_natDegree_of_ne_zero hn
    have h0 : P ≠ 0 := fun h => hn (by simpa using congrArg (fun q : K[X] => q.coeff 2) h)
    rw [degree_eq_natDegree h0]
    exact ne_of_gt (by exact_mod_cast (show 0 < P.natDegree by omega))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hd
  obtain ⟨v,w,_,_,hv⟩ := exists_mul_add_mul_eq_C_resultant P G hP hG (Or.inl (by decide : 2 ≠ 0))
  have hEt : P.eval t = 0 := ht
  have hGt : G.eval t ≠ 0 := by
    intro h
    apply hr
    have he := congrArg (fun p : K[X] => p.eval t) hv
    simpa only [eval_add,eval_mul,eval_C,hEt,h,zero_mul,zero_add] using he.symm
  rw [show G.eval t = (tangentBPolynomial A h).eval t * (tangentLeadingPolynomial A h b f x z).eval t
    from eval_mul] at hGt
  rw [tangentBPolynomial_eval,tangentLeadingPolynomial_eval] at hGt
  have hj := left_ne_zero_of_mul hGt
  have hc := right_ne_zero_of_mul hGt
  have hT : tangentCoefficientB A h (tangentBaseF A h t) t * b +
      tangentCoefficientA6 A h (tangentBaseF A h t) t * finiteLinear A.a6 h 1 b f x = 0 :=
    (tangentIncidencePolynomial_eval A h b f x t).symm.trans hEt
  exact ⟨t,(x-t)/b,z/b,hj,recover_tangentThird A h t b f x z ha hb hj heq hT hc⟩

#print axioms exists_tangentThirdParameters

end
end Mumford.CubicDivisorTransition
