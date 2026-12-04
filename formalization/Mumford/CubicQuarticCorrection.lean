import Mumford.CubicFacePolynomials

/-!
# Removal of the mixed quartic terms in the two Newton charts

The direction of the quadratic correction in `p` cancels the terms
assigned to the pair `q r`, and the other two directions are analogous.
The coefficients are checked against the local chart formulas over
every characteristic-zero field.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private structure AxisCoefficients (K : Type*) where
  c1 : K
  c2 : K
  c3 : K
  c4 : K

private def AxisCoefficients.toPolynomial (c : AxisCoefficients K) : K[X] :=
  monomial 1 c.c1 + monomial 2 c.c2 + monomial 3 c.c3 + monomial 4 c.c4

private def axisCoefficients0 : NewtonAxis → AxisCoefficients K
  | .p => ⟨-16064 / 5145, 20320 / 1029, -223936 / 5145, 137632 / 5145⟩
  | .q => ⟨6592 / 1715, 41408 / 1715, 33584 / 1715, -16368 / 343⟩
  | .r => ⟨-1216 / 343, 6432 / 245, -2368 / 35, 224 / 5⟩

private def axisCoefficients1 : NewtonAxis → AxisCoefficients K
  | .p => ⟨1048 / 25, -11652 / 25, 47288 / 25, -36652 / 25⟩
  | .q => ⟨312 / 25, -1084 / 25, 312 / 5, -756 / 25⟩
  | .r => ⟨1576 / 375, -1928 / 375, 1042 / 375, -14 / 25⟩

theorem delta0_eq : delta0 K = 256 / 1715 := by
  norm_num [delta0, newtonQuartic0, scaledQuartic0, scaleDirection, inverseNumerator0, localForms0]

theorem delta1_eq : delta1 K = -32 / 25 := by
  norm_num [delta1, newtonQuartic1, scaledQuartic1, scaleDirection, inverseNumerator1, localForms1]

private theorem edge0_eq_axisCoefficients (a : NewtonAxis) :
    edge0 K a = (axisCoefficients0 a).toPolynomial := by
  apply Polynomial.funext
  intro s
  rw [edge0, eval_sub, eval_C]
  have hm := map_newtonQuartic0 (evalRingHom s) (C (150 : K)⁻¹) (C (35 : K)⁻¹)
    (a.slice X)
  simp only [mapNewtonCoordinates_slice, coe_evalRingHom, eval_X, eval_C] at hm
  rw [hm, delta0_eq]
  cases a <;>
    simp [AxisCoefficients.toPolynomial, axisCoefficients0, NewtonAxis.slice, newtonQuartic0,
      scaledQuartic0, scaleDirection, inverseNumerator0, localForms0] <;> ring

private theorem edge1_eq_axisCoefficients (a : NewtonAxis) :
    edge1 K a = (axisCoefficients1 a).toPolynomial := by
  apply Polynomial.funext
  intro s
  rw [edge1, eval_sub, eval_C]
  have hm := map_newtonQuartic1 (evalRingHom s) (C (150 : K)⁻¹) (C (25 : K)⁻¹)
    (a.slice X)
  simp only [mapNewtonCoordinates_slice, coe_evalRingHom, eval_X, eval_C] at hm
  rw [hm, delta1_eq]
  cases a <;>
    simp [AxisCoefficients.toPolynomial, axisCoefficients1, NewtonAxis.slice, newtonQuartic1,
      scaledQuartic1, scaleDirection, inverseNumerator1, localForms1] <;> ring

private def mixedQuotient0 (a : NewtonAxis) (p q r t : K) : K :=
  match a with
  | .p =>
    -830477 / 3430 * p ^ 2 + 1481567 / 51450 * p * q - 1957477 / 7350 * p * r +
      5031241 / 17150 * p * t + 167416 / 1715 * q ^ 2 + 832 / 245 * q * r -
      209592 / 1715 * q * t - 680 / 7 * r ^ 2 + 41736 / 245 * r * t - 88944 / 1715 * t ^ 2
  | .q =>
    628003 / 5145 * p ^ 2 + 153346 / 735 * p * r - 778562 / 5145 * p * t +
      16603 / 105 * r ^ 2 - 42978 / 245 * r * t + 46931 / 1029 * t ^ 2
  | .r =>
    -625776 / 8575 * p ^ 2 + 7352 / 343 * p * q + 651304 / 5145 * p * t +
      1889288 / 25725 * q ^ 2 - 2718176 / 25725 * q * t - 1148792 / 25725 * t ^ 2

private def mixedQuotient1 (a : NewtonAxis) (p q r t : K) : K :=
  match a with
  | .p =>
    -51631 / 30 * p ^ 2 - 135633 / 250 * p * q - 157741 / 750 * p * r +
      74057 / 150 * p * t - 6881 / 125 * q ^ 2 - 784 / 25 * q * r +
      27797 / 375 * q * t - 889 / 125 * r ^ 2 + 3241 / 125 * r * t - 782 / 25 * t ^ 2
  | .q =>
    -672581 / 375 * p ^ 2 - 131698 / 375 * p * r + 305663 / 375 * p * t -
      9107 / 375 * r ^ 2 + 11017 / 125 * r * t - 39658 / 375 * t ^ 2
  | .r =>
    -13398 / 5 * p ^ 2 - 7756 / 5 * p * q + 46832 / 25 * p * t -
      9198 / 25 * q ^ 2 + 15104 / 25 * q * t - 7154 / 25 * t ^ 2

/-- The quadratic coordinate correction at `o₀`. -/
def correction0 (c : NewtonCoordinates K) : NewtonCoordinates K :=
  ⟨6 * mixedQuotient0 .p c.p c.q c.r c.t, 6 * mixedQuotient0 .q c.p c.q c.r c.t,
    6 * mixedQuotient0 .r c.p c.q c.r c.t, 0⟩

/-- The quadratic coordinate correction at `o₁`. -/
def correction1 (c : NewtonCoordinates K) : NewtonCoordinates K :=
  ⟨(-3 / 4) * mixedQuotient1 .p c.p c.q c.r c.t,
    (-3 / 4) * mixedQuotient1 .q c.p c.q c.r c.t,
    (-3 / 4) * mixedQuotient1 .r c.p c.q c.r c.t, 0⟩

/-- The expression left in degree four at `o₀` after the change of variables. -/
theorem quartic_after_correction0 (p q r t : K) :
    newtonQuartic0 (150 : K)⁻¹ (35 : K)⁻¹ ⟨p, q, r, t⟩ +
      (-1 / 6) * ((correction0 ⟨p, q, r, t⟩).p * q * r +
        p * (correction0 ⟨p, q, r, t⟩).q * r + p * q * (correction0 ⟨p, q, r, t⟩).r) =
      delta0 K * t ^ 4 +
        MvPolynomial.eval (fun | .p => p | .q => q | .r => r | .t => t | .z => 0)
          (axisQuartic .p (edge0 K .p) + axisQuartic .q (edge0 K .q) + axisQuartic .r (edge0 K .r)) := by
  rw [delta0_eq, edge0_eq_axisCoefficients, edge0_eq_axisCoefficients, edge0_eq_axisCoefficients]
  simp [newtonQuartic0, scaledQuartic0, scaleDirection, inverseNumerator0, localForms0, correction0,
    mixedQuotient0, axisQuartic, AxisCoefficients.toPolynomial, axisCoefficients0, NewtonAxis.coordinate,
    Polynomial.coeff_add, Polynomial.coeff_monomial]
  ring

/-- The expression left in degree four at `o₁` after the change of variables. -/
theorem quartic_after_correction1 (p q r t : K) :
    newtonQuartic1 (150 : K)⁻¹ (25 : K)⁻¹ ⟨p, q, r, t⟩ +
      (4 / 3) * ((correction1 ⟨p, q, r, t⟩).p * q * r +
        p * (correction1 ⟨p, q, r, t⟩).q * r + p * q * (correction1 ⟨p, q, r, t⟩).r) =
      delta1 K * t ^ 4 +
        MvPolynomial.eval (fun | .p => p | .q => q | .r => r | .t => t | .z => 0)
          (axisQuartic .p (edge1 K .p) + axisQuartic .q (edge1 K .q) + axisQuartic .r (edge1 K .r)) := by
  rw [delta1_eq, edge1_eq_axisCoefficients, edge1_eq_axisCoefficients, edge1_eq_axisCoefficients]
  simp [newtonQuartic1, scaledQuartic1, scaleDirection, inverseNumerator1, localForms1, correction1,
    mixedQuotient1, axisQuartic, AxisCoefficients.toPolynomial, axisCoefficients1, NewtonAxis.coordinate,
    Polynomial.coeff_add, Polynomial.coeff_monomial]
  ring

end

end Mumford.Cubic
