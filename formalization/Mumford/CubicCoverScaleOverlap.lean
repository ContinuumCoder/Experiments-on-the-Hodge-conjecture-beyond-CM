import Mumford.CubicDivisorTransition

/-! The original and square-root-normalized equations use the same
projective overlap maps. All identities hold over a commutative ring. -/

namespace Mumford.CubicDivisorTransition

variable {R : Type*} [CommRing R]

def twistedFiniteEquation (A : CubicCoefficients R) (c h e b f x z : R) : R :=
  e*z^2 + c*(finiteEquation A h e b f x z - e*z^2)

def twistedInfinityEquation (A : CubicCoefficients R) (c k e b f x z : R) : R :=
  e*z^2 + c*(infinityEquation A k e b f x z - e*z^2)

/-- Multiplying the branch term by a base scalar preserves the exact
transition of the two compact equations. -/
theorem twistedEquation_transition (A : CubicCoefficients R) (c : R) (k : Rˣ) (e b f x z : R) :
    (k : R) * twistedFiniteEquation A c (↑k⁻¹ : R) ((k : R)*e) b f ((k : R)*x) ((↑k⁻¹ : R)*z) =
      twistedInfinityEquation A c k e b f x z := by
  let r := (k : R)
  let l := (↑k⁻¹ : R)
  have h := equation_transition A k e b f x z
  have hh : r * (r*e*(l*z)^2) = e*z^2 := by
    calc
      _ = (r*l)^2*(e*z^2) := by ring
      _ = _ := by rw [show r*l = 1 from k.mul_inv,one_pow,one_mul]
  change r * (r*e*(l*z)^2 + c*(finiteEquation A l (r*e) b f (r*x) (l*z) - r*e*(l*z)^2)) = _
  calc
    _ = r * (r*e*(l*z)^2) + c*(r * finiteEquation A l (r*e) b f (r*x) (l*z) - r * (r*e*(l*z)^2)) := by ring
    _ = _ := by rw [hh,show r * finiteEquation A l (r*e) b f (r*x) (l*z) = _ from h]; rfl

theorem twistedFiniteEquation_coverScale (A : CubicCoefficients R) (s h e b f x z : R) :
    twistedFiniteEquation A (s^2) h e b f x (s*z) = s^2 * finiteEquation A h e b f x z := by
  simp only [twistedFiniteEquation,finiteEquation]
  ring

theorem twistedInfinityEquation_coverScale (A : CubicCoefficients R) (s k e b f x z : R) :
    twistedInfinityEquation A (s^2) k e b f x (s*z) = s^2 * infinityEquation A k e b f x z := by
  simp only [twistedInfinityEquation,infinityEquation]
  ring

/-- The square-root substitution commutes with the base inversion on the
projective overlap. The displayed equality uses the actual cubic equation
and the same unit `k` on both sides. -/
theorem normalizedCoverScale_agrees_on_overlap (A : CubicCoefficients R) (s : R) (k : Rˣ) (e b f x z : R) :
    (k : R) * twistedFiniteEquation A (s^2) (↑k⁻¹ : R) ((k : R)*e) b f ((k : R)*x) (s*((↑k⁻¹ : R)*z)) =
      twistedInfinityEquation A (s^2) k e b f x (s*z) := by
  rw [show s*((↑k⁻¹ : R)*z) = (↑k⁻¹ : R)*(s*z) by ring,twistedEquation_transition]

theorem coverScale_commutes_sign (s z : R) : s * (-z) = -(s*z) := mul_neg _ _

#print axioms twistedEquation_transition
#print axioms normalizedCoverScale_agrees_on_overlap

end Mumford.CubicDivisorTransition
