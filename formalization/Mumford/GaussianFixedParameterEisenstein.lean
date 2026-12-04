import Mumford.QuadraticParameterIntegral
import Mumford.CubicBranchQuarticPencil

/-! The branch equation at each nonzero Gaussian parameter is
Eisenstein at the remaining elliptic parameter. -/

namespace Mumford.DoubleSolid

open Mumford.Cubic MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev A := MvPolynomial (Fin 3) ℂ

def monicIncidencePolynomial (z : ℂ) : A :=
  C (z ^ 3) - X 0 * C (z ^ 2) + X 1 * C z - X 2

abbrev monicIncidenceProduct (p : IncidenceIndex → ℂ) (block : Fin 4 → IncidenceIndex) : A :=
  ∏ j, monicIncidencePolynomial (p (block j))

theorem monicIncidencePolynomial_ne_zero (z : ℂ) : monicIncidencePolynomial z ≠ 0 := by
  intro h
  let a : Fin 3 → ℂ := ![0,0,z^3-1]
  have he : eval a (monicIncidencePolynomial z) = 1 := by
    simp only [monicIncidencePolynomial,map_add,map_sub,map_mul,eval_C,eval_X]
    change z^3 - 0 * z^2 + 0*z - (z^3-1) = 1
    ring
  rw [h,map_zero] at he
  exact zero_ne_one he

private abbrev P (p : IncidenceIndex → ℂ) := monicIncidenceProduct p Sum.inl
private abbrev Q (p : IncidenceIndex → ℂ) := monicIncidenceProduct p Sum.inr
private abbrev s : A[X] := Polynomial.X
private abbrev coeffOf (c : ℂ) : A[X] := Polynomial.C (C c)

def gaussianFixedEllipticFactor (p : IncidenceIndex → ℂ) (c : ℂ) : A[X] :=
  coeffOf c * (s - 1) * (coeffOf c ^ 2 * s * Polynomial.C (P p) + (s-1) * Polynomial.C (Q p))

theorem gaussianFixedEllipticFactor_eval_zero (p : IncidenceIndex → ℂ) (c : ℂ) :
    (gaussianFixedEllipticFactor p c).eval 0 = C c * Q p := by
  simp only [gaussianFixedEllipticFactor, s, coeffOf, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul,mul_zero,zero_add,zero_sub,neg_mul,mul_neg,one_mul,mul_one,neg_neg]

theorem gaussianFixedEllipticFactor_coeff_zero_ne_zero (p : IncidenceIndex → ℂ) {c : ℂ} (hc : c ≠ 0) :
    (gaussianFixedEllipticFactor p c).coeff 0 ≠ 0 := by
  have h := (Polynomial.coeff_zero_eq_aeval_zero (gaussianFixedEllipticFactor p c)).trans
    (show Polynomial.aeval (0 : A) (gaussianFixedEllipticFactor p c) = _ from
      gaussianFixedEllipticFactor_eval_zero p c)
  rw [h]
  have hc' : (C c : A) ≠ 0 := by
    intro h
    apply hc
    apply C_injective (Fin 3) ℂ
    exact h.trans (map_zero C).symm
  exact mul_ne_zero hc'
    (Finset.prod_ne_zero_iff.mpr (fun j _ => monicIncidencePolynomial_ne_zero (p (.inr j))))

theorem gaussianFixedEllipticDoubleCover_irreducible (p : IncidenceIndex → ℂ) {c : ℂ} (hc : c ≠ 0) :
    Irreducible (Polynomial.X^2 - Polynomial.C (s * gaussianFixedEllipticFactor p c) : A[X][X]) :=
  quadraticParameterPolynomial_irreducible _ (gaussianFixedEllipticFactor_coeff_zero_ne_zero p hc)

#print axioms gaussianFixedEllipticDoubleCover_irreducible

end
end Mumford.DoubleSolid
