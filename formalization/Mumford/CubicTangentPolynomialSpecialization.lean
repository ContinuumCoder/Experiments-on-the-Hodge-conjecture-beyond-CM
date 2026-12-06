import Mumford.CubicTangentDominance

/-! The tests defining the covered open commute with specialization. -/

namespace Mumford.CubicDivisorTransition

open Polynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private def baseLinePolynomialOver (A : CubicCoefficients R) (a h : R) : R[X] :=
  -C a * finiteLinear (A.a6.map C) (C h) 1 0 0 X

def tangentBPolynomialOver (A : CubicCoefficients R) (a h : R) : R[X] :=
  (C A.a5 + C A.a5Base*C h) * finiteLinear (A.j7.map C) (C h) 1 0 (baseLinePolynomialOver A a h) X *
    finiteLinear (A.j8.map C) (C h) 1 0 (baseLinePolynomialOver A a h) X

def tangentIncidencePolynomialOver (A : CubicCoefficients R) (a h b f x : R) : R[X] :=
  C A.lambda*C h * finiteLinear (A.u.map C) (C h) 1 0 (baseLinePolynomialOver A a h) X *
    finiteLinear (A.v.map C) (C h) 1 0 (baseLinePolynomialOver A a h) X * C b +
  tangentBPolynomialOver A a h * C (finiteLinear A.a6 h 1 b f x)

def tangentLeadingPolynomialOver (A : CubicCoefficients R) (a h b f x z : R) : R[X] :=
  finiteEquation (A.map C) (C h) 0 (C b) (C f-baseLinePolynomialOver A a h) (C x-X) (C z)

def tangentResultantOver (A : CubicCoefficients R) (a h b f x z : R) : R :=
  (tangentIncidencePolynomialOver A a h b f x).resultant
    (tangentBPolynomialOver A a h * tangentLeadingPolynomialOver A a h b f x z) 2 5

private theorem map_finiteLinear (g : R →+* S) (L : LinearCoefficients R) (h e b f x : R) :
    g (finiteLinear L h e b f x) = finiteLinear (L.map g) (g h) (g e) (g b) (g f) (g x) := by
  simp only [finiteLinear,LinearCoefficients.map,map_mul,map_add]

private theorem polynomialMap_finiteLinear (g : R →+* S) (L : LinearCoefficients R) (h e b f x : R[X]) :
    (finiteLinear (L.map C) h e b f x).map g =
      finiteLinear ((L.map g).map C) (h.map g) (e.map g) (b.map g) (f.map g) (x.map g) := by
  cases L
  simp only [finiteLinear,LinearCoefficients.map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]

private theorem map_baseLinePolynomialOver (g : R →+* S) (A : CubicCoefficients R) (a h : R) :
    (baseLinePolynomialOver A a h).map g = baseLinePolynomialOver (A.map g) (g a) (g h) := by
  simp only [baseLinePolynomialOver,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_C,
    polynomialMap_finiteLinear,Polynomial.map_one,Polynomial.map_zero,Polynomial.map_X,CubicCoefficients.map]

theorem map_tangentBPolynomialOver (g : R →+* S) (A : CubicCoefficients R) (a h : R) :
    (tangentBPolynomialOver A a h).map g = tangentBPolynomialOver (A.map g) (g a) (g h) := by
  simp only [tangentBPolynomialOver,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    polynomialMap_finiteLinear,map_baseLinePolynomialOver,Polynomial.map_one,Polynomial.map_zero,
    Polynomial.map_X,CubicCoefficients.map]

theorem map_tangentIncidencePolynomialOver (g : R →+* S) (A : CubicCoefficients R) (a h b f x : R) :
    (tangentIncidencePolynomialOver A a h b f x).map g =
      tangentIncidencePolynomialOver (A.map g) (g a) (g h) (g b) (g f) (g x) := by
  simp only [tangentIncidencePolynomialOver,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    polynomialMap_finiteLinear,map_baseLinePolynomialOver,map_tangentBPolynomialOver,Polynomial.map_one,
    Polynomial.map_zero,Polynomial.map_X,map_finiteLinear,map_one,CubicCoefficients.map]

theorem map_tangentLeadingPolynomialOver (g : R →+* S) (A : CubicCoefficients R) (a h b f x z : R) :
    (tangentLeadingPolynomialOver A a h b f x z).map g =
      tangentLeadingPolynomialOver (A.map g) (g a) (g h) (g b) (g f) (g x) (g z) := by
  unfold tangentLeadingPolynomialOver finiteEquation
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,
    polynomialMap_finiteLinear,map_baseLinePolynomialOver,Polynomial.map_zero,Polynomial.map_X,CubicCoefficients.map]

theorem map_tangentResultantOver (g : R →+* S) (A : CubicCoefficients R) (a h b f x z : R) :
    g (tangentResultantOver A a h b f x z) = tangentResultantOver (A.map g) (g a) (g h) (g b) (g f) (g x) (g z) := by
  let P := tangentIncidencePolynomialOver A a h b f x
  let G := tangentBPolynomialOver A a h * tangentLeadingPolynomialOver A a h b f x z
  have hP := map_tangentIncidencePolynomialOver g A a h b f x
  have hG : G.map g = tangentBPolynomialOver (A.map g) (g a) (g h) *
      tangentLeadingPolynomialOver (A.map g) (g a) (g h) (g b) (g f) (g x) (g z) := by
    change (tangentBPolynomialOver A a h * tangentLeadingPolynomialOver A a h b f x z).map g = _
    rw [Polynomial.map_mul,map_tangentBPolynomialOver,map_tangentLeadingPolynomialOver]
  exact (resultant_map_map P G 2 5 g).symm.trans (congrArg₂ (fun p q => p.resultant q 2 5) hP hG)

variable {K : Type*} [Field K]

theorem tangentIncidencePolynomialOver_eq (A : CubicCoefficients K) (h b f x : K) :
    tangentIncidencePolynomialOver A A.a6.f⁻¹ h b f x = tangentIncidencePolynomial A h b f x := rfl

theorem tangentResultantOver_eq (A : CubicCoefficients K) (h b f x z : K) :
    tangentResultantOver A A.a6.f⁻¹ h b f x z = (tangentIncidencePolynomial A h b f x).resultant
      (tangentBPolynomial A h * tangentLeadingPolynomial A h b f x z) 2 5 := rfl

#print axioms map_tangentIncidencePolynomialOver
#print axioms map_tangentResultantOver

end
end Mumford.CubicDivisorTransition
