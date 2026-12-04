import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-! # Products of eigenforms in the two period calculations

The coefficient polynomials of the quadratic differentials in §§2.5–2.6
have degree at most four and denominator the eight-point branch
polynomial. Their basis is the image of the degree-bounded polynomial
basis under division. The two products are checked in the actual field
of the corresponding cyclic-cover equation.
-/

namespace Mumford.PeriodDifferential

noncomputable section

open Polynomial

variable {K : Type*} [Field K]

def divideBy (D : K[X]) : K[X] →ₗ[K] RatFunc K where
  toFun f := algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) D
  map_add' f g := by simp only [map_add, add_div]
  map_smul' a f := by
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_div_assoc, RingHom.id_apply]

theorem divideBy_injective (D : K[X]) (hD : D ≠ 0) : Function.Injective (divideBy D) := by
  intro f g h
  apply RatFunc.algebraMap_injective
  have hD' : algebraMap K[X] (RatFunc K) D ≠ 0 := fun e =>
    hD (RatFunc.algebraMap_injective K (e.trans (map_zero _).symm))
  exact (div_left_inj' hD').mp h

def quadraticCoefficients (D : K[X]) : Submodule K (RatFunc K) :=
  LinearMap.range ((divideBy D).comp (degreeLT K 5).subtype)

/-- The five fractions `t^j/D` form a basis of the indicated space. -/
def quadraticCoefficientBasis (D : K[X]) (hD : D ≠ 0) : Module.Basis (Fin 5) K (quadraticCoefficients D) :=
  (degreeLT.basis K 5).map (LinearEquiv.ofInjective _ ((divideBy_injective D hD).comp Subtype.val_injective))

theorem quadraticCoefficientBasis_apply (D : K[X]) (hD : D ≠ 0) (j : Fin 5) :
    ((quadraticCoefficientBasis D hD j : quadraticCoefficients D) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (X ^ (j : ℕ)) / algebraMap K[X] (RatFunc K) D := by
  change divideBy D ((degreeLT.basis K 5 j : degreeLT K 5) : K[X]) = _
  rw [degreeLT.basis_val]
  rfl

variable {L : Type*} [Field L] [Algebra K[X] L]

/-- Gaussian case `w^4=PQ`, with the `dt` factors suppressed on both sides. -/
theorem gaussian_product (P Q : K[X]) (z : L) (heq : z ^ 4 = algebraMap K[X] L (P * Q)) (j : Fin 5) :
    z⁻¹ * (algebraMap K[X] L (X ^ (j : ℕ)) / z ^ 3) =
      algebraMap K[X] L (X ^ (j : ℕ)) / algebraMap K[X] L (P * Q) := by
  rw [← heq, ← one_div, div_mul_div_comm, one_mul, ← pow_succ']

/-- Eisenstein case `w^6=P²Q`, with the `dt` factors suppressed on both sides. -/
theorem eisenstein_product (P Q : K[X]) (z : L) (hz : z ≠ 0)
    (heq : z ^ 6 = algebraMap K[X] L (P ^ 2 * Q)) (j : Fin 5) :
    z⁻¹ * (algebraMap K[X] L (X ^ (j : ℕ) * P) / z ^ 5) =
      algebraMap K[X] L (X ^ (j : ℕ)) / algebraMap K[X] L (P * Q) := by
  have hn : algebraMap K[X] L (P ^ 2 * Q) ≠ 0 := heq ▸ pow_ne_zero _ hz
  rw [map_mul, map_pow] at hn
  have hp : algebraMap K[X] L P ≠ 0 := fun h => hn (by simp [h])
  have hq : algebraMap K[X] L Q ≠ 0 := fun h => hn (by simp [h])
  rw [← one_div, div_mul_div_comm, one_mul, ← pow_succ', heq]
  simp only [map_mul, map_pow]
  field_simp [hp, hq]

end

end Mumford.PeriodDifferential
