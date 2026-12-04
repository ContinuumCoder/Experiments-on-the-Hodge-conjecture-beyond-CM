import Mumford.CubicMovingFrames
import Mumford.CubicQuarticReduction

/-! # Fourth coefficients of the moving local cubic equations -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.Cubic Mumford.CubicDivisorTransition

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Quartic coefficient of the actual first translated equation along a branch direction. -/
def firstSectionQuartic (C₀ : PlaneRows K) (lambdaValue : K) (d : Direction K) : K :=
  (equationAlongLine (coefficients C₀ lambdaValue) 0 (branchDirection d)).coeff 4

/-- Quartic coefficient of the actual second translated equation along a branch direction. -/
def secondSectionQuartic (C₀ : PlaneRows K) (lambdaValue h : K) (d : Direction K) : K :=
  (equationAlongLine (coefficients C₀ lambdaValue) (secondSectionCoordinates h) (branchDirection d)).coeff 4

private theorem witness_scaledEquation {R : Type*} [Field R] [CharZero R]
    (s e b f x z : R) :
    150 * finiteEquation (coefficients (witnessRows R) 8) s e b f x z = scaledCubicEquation s e b f x z := by
  norm_num [finiteEquation, finiteLinear, coefficients, witnessRows, uCoefficients,
    vCoefficients, a6Coefficients, jCoefficients, scaledCubicEquation]
  ring

private theorem map_localForms0 (d : Direction K) :
    localForms0 (mapDirection (Polynomial.C : K →+* K[X]) d) = mapNewtonCoordinates Polynomial.C (localForms0 d) := by
  apply NewtonCoordinates.ext <;> simp [mapDirection, mapNewtonCoordinates, localForms0, map_ofNat]

private theorem map_localForms1 (d : Direction K) :
    localForms1 (mapDirection (Polynomial.C : K →+* K[X]) d) = mapNewtonCoordinates Polynomial.C (localForms1 d) := by
  apply NewtonCoordinates.ext <;> simp [mapDirection, mapNewtonCoordinates, localForms1, map_ofNat]

theorem firstSectionQuartic_witness (d : Direction K) :
    150 * firstSectionQuartic (witnessRows K) 8 d = scaledQuartic0 d := by
  let D := mapDirection (Polynomial.C : K →+* K[X]) d
  let P := equationAlongLine (coefficients (witnessRows K) 8) 0 (branchDirection d)
  have e : (150 : K[X]) * P = scaledCubicEquation (X * D.h) 1 (X * D.b) (X * D.f) (X * D.x) 0 := by
    apply Polynomial.funext
    intro s
    simp [P, equationAlongLine_eval, D, mapDirection, branchDirection, scaledCubicEquation]
    rw [mul_comm d.h s, mul_comm d.b s, mul_comm d.f s, mul_comm d.x s]
    simpa [scaledCubicEquation] using witness_scaledEquation (s * d.h) 1 (s * d.b) (s * d.f) (s * d.x) 0
  change 150 * P.coeff 4 = scaledQuartic0 d
  rw [← coeff_C_mul, show C (150 : K) = 150 from map_natCast (Polynomial.C : K →+* K[X]) 150,
    e, expansion_at_o0 X D]
  have hq : scaledQuartic0 D = C (scaledQuartic0 d) := (map_scaledQuartic0 Polynomial.C d).symm
  rw [hq, show localForms0 D = mapNewtonCoordinates C (localForms0 d) from map_localForms0 d]
  simp [mapNewtonCoordinates, coeff_X_pow_mul', coeff_C_mul, ← C_ofNat, ← map_mul, ← map_neg]
  change (scaledQuartic0 D).coeff 0 = scaledQuartic0 d
  rw [hq, coeff_C_zero]

theorem secondSectionQuartic_witness (d : Direction K) :
    150 * secondSectionQuartic (witnessRows K) 8 (-5) d = scaledQuartic1 d := by
  let D := mapDirection (Polynomial.C : K →+* K[X]) d
  let P := equationAlongLine (coefficients (witnessRows K) 8) (secondSectionCoordinates (-5)) (branchDirection d)
  have e : (150 : K[X]) * P =
      scaledCubicEquation (-5 + X * D.h) 1 (X * D.b) (-1 + X * D.f) (1 + X * D.x) 0 := by
    apply Polynomial.funext
    intro s
    simp [P, equationAlongLine_eval, D, mapDirection, branchDirection, secondSectionCoordinates, scaledCubicEquation]
    rw [mul_comm d.h s, mul_comm d.b s, mul_comm d.f s, mul_comm d.x s]
    simpa [scaledCubicEquation] using witness_scaledEquation (-5 + s * d.h) 1 (s * d.b) (-1 + s * d.f) (1 + s * d.x) 0
  change 150 * P.coeff 4 = scaledQuartic1 d
  rw [← coeff_C_mul, show C (150 : K) = 150 from map_natCast (Polynomial.C : K →+* K[X]) 150,
    e, expansion_at_o1 X D]
  have hq : scaledQuartic1 D = C (scaledQuartic1 d) := (map_scaledQuartic1 Polynomial.C d).symm
  rw [hq, show localForms1 D = mapNewtonCoordinates C (localForms1 d) from map_localForms1 d]
  simp [mapNewtonCoordinates, coeff_X_pow_mul', coeff_C_mul, ← C_ofNat, ← map_mul, ← map_neg]
  change (scaledQuartic1 D).coeff 0 = scaledQuartic1 d
  rw [hq, coeff_C_zero]

#print axioms firstSectionQuartic_witness
#print axioms secondSectionQuartic_witness

end

end Mumford.CubicPlaneConfiguration
