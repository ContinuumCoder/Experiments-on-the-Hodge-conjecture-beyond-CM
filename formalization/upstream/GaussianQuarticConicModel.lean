import Mumford.DoublePlaneProjection
import Mumford.TernaryQuadraticPolynomialSolution
import MumfordUpstream.GaussianQuarticBranchLine

/-! Projection of a double plane from a point common to its branch
line and residual cubic gives a conic over the field of slopes. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.DoubleSolid
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

private theorem affineExpression_natDegree_le {R : Type*} [CommRing R] (a b c d e : R) :
    (Polynomial.C a * (Polynomial.C b - (Polynomial.C c + Polynomial.C d * Polynomial.X)) +
      Polynomial.C e * Polynomial.X).natDegree ≤ 1 := by
  have hLinear (u : R) : (Polynomial.C u * (Polynomial.X : R[X])).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  apply (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hLinear _))
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hLinear _))

private theorem affineNodeSlope_branchForm_natDegree_le (l r t z y : ℂ) (hr : r ≠ l) :
    (affineNodeSlope y (monicPlaneRestriction l r t (monicIncidencePolynomial z))).natDegree ≤ 1 := by
  let E := affineNodeSlope y
  have hC (a : ℂ) : E (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := E.commutes a
  have h₀ : E (MvPolynomial.X 0) =
      Polynomial.C (Polynomial.C y) + Polynomial.C (Polynomial.X : ℂ[X]) * Polynomial.X :=
    MvPolynomial.aeval_X _ _
  have h₁ : E (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.aeval_X _ _
  change (E (monicPlaneRestriction l r t (monicIncidencePolynomial z))).natDegree ≤ 1
  rw [monicPlaneRestriction_affine_branchForm _ _ _ _ hr]
  simp only [map_mul E, map_add E, map_sub E, hC, h₀, h₁]
  exact affineExpression_natDegree_le _ _ _ _ _

private theorem affineNodeSlope_residual_natDegree_le
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s t y : ℂ) :
    (affineNodeSlope y (gaussianQuarticPlaneResidual p c s t)).natDegree ≤ 3 := by
  have hr : r p ≠ l p := hp.ne (by decide)
  let E := affineNodeSlope y
  have hC (a : ℂ) : E (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := E.commutes a
  have hProd (b : Fin 4 → IncidenceIndex) :
      (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0,
        E (monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial (p (b i))))).natDegree ≤ 3 := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, 1 :=
        Finset.sum_le_sum fun i _ => affineNodeSlope_branchForm_natDegree_le _ _ _ _ _ hr
      _ = 3 := by decide
  change (E (gaussianQuarticPlaneResidual p c s t)).natDegree ≤ 3
  simp only [gaussianQuarticPlaneResidual, map_add E, map_mul E, map_prod E, hC]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inl))
      ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inr)))

def gaussianQuarticConicPolynomial (p : IncidenceIndex → ℂ) (c s t y : ℂ) : ℂ[X][X] :=
  affineNodeQuadratic (gaussianQuarticPlaneResidual p c s t) (l p+r p+y)

theorem gaussianQuarticConicPolynomial_degree_le_two (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s t y : ℂ) :
    (gaussianQuarticConicPolynomial p c s t y).natDegree ≤ 2 :=
  affineNodeQuadratic_natDegree_le _ _ (affineNodeSlope_residual_natDegree_le p hp c s t _)

/-- On the actual plane fibre, the substitution through the branch
node makes the radicand a square times the stated quadratic. -/
theorem gaussianQuarticConic_radicand (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c s t y : ℂ)
    (hy : MvPolynomial.eval ![l p+r p+y,0] (gaussianQuarticPlaneResidual p c s t) = 0) :
    affineNodeSlope (l p+r p+y) (gaussianQuarticPlaneRadicand p hp c s t) =
      Polynomial.C (Polynomial.C (c*s*(s-1))) * Polynomial.X ^ 2 * gaussianQuarticConicPolynomial p c s t y := by
  let E := affineNodeSlope (l p+r p+y)
  have hC (a : ℂ) : E (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := E.commutes a
  change E (gaussianQuarticPlaneRadicand p hp c s t) = _
  rw [gaussianQuarticPlaneRadicand_factor, mul_assoc, map_mul E, hC]
  have h := affineNodeSlope_branchFactor _ _ hy
  change E (MvPolynomial.X 1 * gaussianQuarticPlaneResidual p c s t) =
    Polynomial.X ^ 2 * gaussianQuarticConicPolynomial p c s t y at h
  rw [h, ← mul_assoc]

#print axioms gaussianQuarticConicPolynomial_degree_le_two
#print axioms gaussianQuarticConic_radicand

end
end MumfordUpstream.GaussianWeierstrassScheme
