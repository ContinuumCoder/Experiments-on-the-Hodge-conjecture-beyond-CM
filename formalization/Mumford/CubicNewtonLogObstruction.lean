import Mumford.CubicNativeLogDifferential
import Mumford.CubicLogNormalCrossingResidue
import Mumford.CubicNewtonStrictEquationOverlap

/-! The logarithmic condition is the kernel of differentiation modulo
simple poles. The representative of the obstruction has the transition
law of a double pole on the actual affine intersections. -/

namespace Mumford.Cubic

open KaehlerDifferential
open scoped Pointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The numerator of the derivative of a simple-pole form, written
over the square of the original denominator. -/
def simplePoleDerivativeNumerator (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    ⋀[A]^(q+1) Ω[A⁄ℂ] :=
  t • nativeExteriorDerivative A q w - logNumeratorMap q t w

/-- The exterior derivative modulo simple poles is linear over the ring
of regular functions. -/
def simplePoleDerivativeObstruction (q : ℕ) (t : A) :
    (⋀[A]^q Ω[A⁄ℂ]) →ₗ[A] QuotSMulTop t (⋀[A]^(q+1) Ω[A⁄ℂ]) :=
  -logNumeratorObstruction q t

theorem simplePoleDerivativeObstruction_apply (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    simplePoleDerivativeObstruction q t w =
      (Submodule.mkQ _) (simplePoleDerivativeNumerator q t w) := by
  have h : (Submodule.mkQ (t • (⊤ : Submodule A (⋀[A]^(q+1) Ω[A⁄ℂ]))))
      (t • nativeExteriorDerivative A q w) = 0 := by
    change Submodule.Quotient.mk (t • nativeExteriorDerivative A q w) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  change -(Submodule.mkQ _) (logNumeratorMap q t w) = (Submodule.mkQ _)
    (t • nativeExteriorDerivative A q w - logNumeratorMap q t w)
  rw [map_sub, h, zero_sub]

theorem simplePoleDerivativeObstruction_ker (q : ℕ) (t : A) :
    LinearMap.ker (simplePoleDerivativeObstruction q t) = logNumeratorLattice (K := ℂ) q t := by
  rw [← logNumeratorObstruction_ker]
  ext w
  change -logNumeratorObstruction q t w = 0 ↔ logNumeratorObstruction q t w = 0
  simp only [neg_eq_zero]

theorem simplePoleDerivativeNumerator_changeEquation (q : ℕ) (t u : A)
    (w : ⋀[A]^q Ω[A⁄ℂ]) :
    simplePoleDerivativeNumerator q (u * t) (u • w) =
      u ^ 2 • simplePoleDerivativeNumerator q t w := by
  simp only [simplePoleDerivativeNumerator,nativeExteriorDerivative_smul,
    map_smul (logNumeratorMap (K := ℂ) q (u * t)),logNumeratorMap_mul,
    smul_add,smul_sub,smul_smul]
  rw [show (u * t) * u = u ^ 2 * t by ring, ← pow_two u]
  abel

namespace Toric

/-- On every common affine Newton face, the derivative numerators in
the two charts differ by the square of the actual boundary transition unit. -/
theorem faceExceptionalBoundary_derivativeNumerator_overlap (S : NewtonFace)
    (a b : Fin 29) (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (q : ℕ) (w : ⋀[NewtonFaceRing S]^q Ω[NewtonFaceRing S⁄ℂ]) :
    let tₐ := rayRingRestriction ha ((actualNewtonChartPolynomialEquiv a).symm (chartExceptionalEquation a))
    let tᵦ := rayRingRestriction hb ((actualNewtonChartPolynomialEquiv b).symm (chartExceptionalEquation b))
    let u := (faceHeightTransition S a b ha hb exceptionalBoundaryHeight).val
    simplePoleDerivativeNumerator q tₐ (u • w) =
      u ^ 2 • simplePoleDerivativeNumerator q tᵦ w := by
  dsimp only
  rw [faceExceptionalBoundary_overlap S a b ha hb]
  exact simplePoleDerivativeNumerator_changeEquation _ _ _ _

#print axioms simplePoleDerivativeObstruction_ker
#print axioms faceExceptionalBoundary_derivativeNumerator_overlap

end Toric
end
end Mumford.Cubic
