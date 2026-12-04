import Mumford.CubicDirectionalDerivative
import Mumford.CubicLocalJets

/-!
# The covering coordinate and the derivative of a simple pole

Partial differentiation on the affine chart is extended to rational
functions by localizing its homomorphism to the dual numbers. For
the actual two chart equations, the derivative of a simple pole is
the multiple of the double pole with numerator `z` in the manuscript.
-/

namespace Mumford.Cubic

open MvPolynomial TrivSqZeroExt
open scoped nonZeroDivisors

noncomputable section

abbrev ChartFunctionField (K : Type*) [Field K] := FractionRing (JetPolynomial K)

variable {K : Type*} [Field K]

private def polynomialPartialDual (j : Fin 5) : JetPolynomial K →+* DualNumber (ChartFunctionField K) where
  toFun f := dualLift (algebraMap (JetPolynomial K) (ChartFunctionField K) f)
    (algebraMap (JetPolynomial K) (ChartFunctionField K) (pderiv j f))
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by apply TrivSqZeroExt.ext <;> simp
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp only [fst_dualLift, fst_mul, map_mul]
    · simp only [snd_dualLift, snd_mul, fst_dualLift, smul_eq_mul, op_smul_eq_mul, pderiv_mul,
        map_add, map_mul]
      ring

private theorem chartAlgebraMap_ne_zero {g : JetPolynomial K} (hg : g ≠ 0) :
    algebraMap (JetPolynomial K) (ChartFunctionField K) g ≠ 0 := by
  intro hz
  exact hg ((IsFractionRing.injective (JetPolynomial K) (ChartFunctionField K))
    (hz.trans (map_zero _).symm))

/-- The extension of the directional dual-number evaluation to rational functions. -/
def rationalPartialDual (j : Fin 5) : ChartFunctionField K →+* DualNumber (ChartFunctionField K) :=
  IsLocalization.lift (M := (JetPolynomial K)⁰) (g := polynomialPartialDual j) fun s => by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change (dualLift (algebraMap (JetPolynomial K) (ChartFunctionField K) s)
      (algebraMap (JetPolynomial K) (ChartFunctionField K) (pderiv j (s : JetPolynomial K)))).fst ≠ 0
    rw [fst_dualLift]
    exact chartAlgebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.property)

def rationalPartialDerivative (j : Fin 5) (f : ChartFunctionField K) : ChartFunctionField K :=
  (rationalPartialDual j f).snd

theorem rationalPartialDual_polynomial (j : Fin 5) (g : JetPolynomial K) :
    rationalPartialDual j (algebraMap (JetPolynomial K) (ChartFunctionField K) g) =
      dualLift (algebraMap (JetPolynomial K) (ChartFunctionField K) g)
        (algebraMap (JetPolynomial K) (ChartFunctionField K) (pderiv j g)) := by
  unfold rationalPartialDual
  rw [IsLocalization.lift_eq]
  rfl

theorem rationalPartialDerivative_inverse_polynomial (j : Fin 5) {g : JetPolynomial K}
    (hg : g ≠ 0) :
    rationalPartialDerivative j (algebraMap (JetPolynomial K) (ChartFunctionField K) g)⁻¹ =
      -(algebraMap (JetPolynomial K) (ChartFunctionField K) (pderiv j g)) /
        (algebraMap (JetPolynomial K) (ChartFunctionField K) g) ^ 2 := by
  let v := algebraMap (JetPolynomial K) (ChartFunctionField K) g
  let w := algebraMap (JetPolynomial K) (ChartFunctionField K) (pderiv j g)
  let D := rationalPartialDual j v
  have hp : D = dualLift v w := rationalPartialDual_polynomial j g
  have hv : v ≠ 0 := chartAlgebraMap_ne_zero hg
  have hfst : D.fst ≠ 0 := by rw [hp, fst_dualLift]; exact hv
  have hprod : D * rationalPartialDual j v⁻¹ = 1 := by
    dsimp only [D]
    rw [← map_mul, mul_inv_cancel₀ hv, map_one]
  have h_inv : rationalPartialDual j v⁻¹ = D⁻¹ := by
    calc
      _ = D⁻¹ * (D * rationalPartialDual j v⁻¹) := by
        rw [← mul_assoc, TrivSqZeroExt.inv_mul_cancel hfst, one_mul]
      _ = D⁻¹ := by rw [hprod, mul_one]
  change (rationalPartialDual j v⁻¹).snd = -w / v ^ 2
  rw [h_inv, hp, snd_inv, fst_dualLift, snd_dualLift, smul_eq_mul, op_smul_eq_mul]
  field_simp

variable (K) [CharZero K]

def normalizedLocalChart0 : JetPolynomial K := C (150 : K)⁻¹ * localChartEquation0 K
def normalizedLocalChart1 : JetPolynomial K := C (150 : K)⁻¹ * localChartEquation1 K

theorem normalizedLocalChart0_pderiv_z :
    pderiv (Fin.last 4) (normalizedLocalChart0 K) = C (2 : K) * X (Fin.last 4) := by
  have h : pderiv (Fin.last 4) (localChartEquation0 K) = C (300 : K) * X (Fin.last 4) := by
    simp [localChartEquation0, scaledCubicEquation, pderiv_ofNat, smul_eq_mul, Fin.last, map_ofNat]
    ring
  rw [normalizedLocalChart0, pderiv_C_mul, h, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

theorem normalizedLocalChart1_pderiv_z :
    pderiv (Fin.last 4) (normalizedLocalChart1 K) = C (2 : K) * X (Fin.last 4) := by
  have h : pderiv (Fin.last 4) (localChartEquation1 K) = C (300 : K) * X (Fin.last 4) := by
    simp [localChartEquation1, scaledCubicEquation, pderiv_ofNat, smul_eq_mul, Fin.last, map_ofNat]
    ring
  rw [normalizedLocalChart1, pderiv_C_mul, h, ← mul_assoc, ← map_mul]
  congr 1
  norm_num

private theorem coordinate_div_sq_eq_half_derivative {f : JetPolynomial K}
    (hd : pderiv (Fin.last 4) f = C (2 : K) * X (Fin.last 4)) :
    let z := algebraMap (JetPolynomial K) (ChartFunctionField K) (X (Fin.last 4))
    let F := algebraMap (JetPolynomial K) (ChartFunctionField K) f
    z / F ^ 2 = (-1 / 2) * rationalPartialDerivative (Fin.last 4) F⁻¹ := by
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hd
    exact (mul_ne_zero (by simp) (X_ne_zero _)) hd.symm
  dsimp only
  rw [rationalPartialDerivative_inverse_polynomial _ hf, hd, map_mul]
  have htwo : algebraMap (JetPolynomial K) (ChartFunctionField K) (C (2 : K)) = 2 := by
    rw [map_ofNat, map_ofNat]
  rw [htwo]
  ring

theorem coordinate_div_sq_eq_half_derivative0 :
    let z := algebraMap (JetPolynomial K) (ChartFunctionField K) (X (Fin.last 4))
    let F := algebraMap (JetPolynomial K) (ChartFunctionField K) (normalizedLocalChart0 K)
    z / F ^ 2 = (-1 / 2) * rationalPartialDerivative (Fin.last 4) F⁻¹ :=
  coordinate_div_sq_eq_half_derivative K (normalizedLocalChart0_pderiv_z K)

theorem coordinate_div_sq_eq_half_derivative1 :
    let z := algebraMap (JetPolynomial K) (ChartFunctionField K) (X (Fin.last 4))
    let F := algebraMap (JetPolynomial K) (ChartFunctionField K) (normalizedLocalChart1 K)
    z / F ^ 2 = (-1 / 2) * rationalPartialDerivative (Fin.last 4) F⁻¹ :=
  coordinate_div_sq_eq_half_derivative K (normalizedLocalChart1_pderiv_z K)

end

end Mumford.Cubic
