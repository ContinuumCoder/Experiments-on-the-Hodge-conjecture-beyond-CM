import MumfordUpstream.GaussianWeierstrassOddOpen
import MumfordUpstream.GaussianWeierstrassSmooth

/-! The regular Gaussian coordinates on the full marked Weierstrass
chart before projective compactification of the fixed fibres. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic

noncomputable section

set_option maxHeartbeats 260000

private abbrev B (p : IncidenceIndex → ℂ) := WeierstrassOpenRing p
private abbrev t : WeierstrassBase := MvPolynomial.X 3
private abbrev x : WeierstrassBase := MvPolynomial.X 4

/-- The quartic pencil with the original parameter squared. -/
def gaussianUntwistedRadicand {A : Type*} [CommRing A] (c s P Q : A) : A :=
  s * (s - 1) * (c ^ 2 * P * s + Q * (s - 1))

private theorem normalizeOrdinate {A : Type*} [CommRing A] (c s P Q a y : A) (d : Aˣ)
    (hd : (d : A) = P * s ^ 2 * (s - 1)) (ha : a = c * (d : A))
    (hy : y ^ 2 = a ^ 3 + (P * Q * (s ^ 3 * (s - 1) ^ 3)) * a) :
    (y * (↑d⁻¹ : A)) ^ 2 = c * gaussianUntwistedRadicand c s P Q := by
  unfold gaussianUntwistedRadicand
  have h : y ^ 2 = (d : A) ^ 2 * (c * s * (s - 1) * (c ^ 2 * P * s + Q * (s - 1))) := by
    rw [hy, ha, hd]
    ring
  rw [mul_pow, h]
  calc
    _ = ((d : A) * (↑d⁻¹ : A)) ^ 2 * (c * s * (s - 1) * (c ^ 2 * P * s + Q * (s - 1))) := by ring
    _ = _ := by rw [d.mul_inv, one_pow, one_mul]; ac_rfl

def secondIncidenceProduct (p : IncidenceIndex → ℂ) : WeierstrassBase :=
  ∏ j : Fin 4, incidence (p (.inr j))

theorem incidenceProduct_eq_blocks (p : IncidenceIndex → ℂ) :
    incidenceProduct p = firstIncidenceProduct p * secondIncidenceProduct p :=
  Fintype.prod_sum_type _

/-- The denominator used to normalize the original Weierstrass ordinate. -/
def gaussianOrdinateDenominator (p : IncidenceIndex → ℂ) : (B p)ˣ :=
  (weierstrassParameterUnit p)⁻¹ * weierstrassXUnit p

theorem gaussianOrdinateDenominator_val (p : IncidenceIndex → ℂ) :
    (gaussianOrdinateDenominator p : B p) = openBase p (firstIncidenceProduct p * t ^ 2 * (t - 1)) := by
  let c := weierstrassParameterUnit p
  have h := weierstrassParameterUnit_mul_denominator p
  change (↑c⁻¹ : B p) * (weierstrassXUnit p : B p) = _
  change (c : B p) * openBase p (firstIncidenceProduct p * t ^ 2 * (t - 1)) =
    (weierstrassXUnit p : B p) at h
  calc
    _ = (↑c⁻¹ : B p) * ((c : B p) * openBase p (firstIncidenceProduct p * t ^ 2 * (t - 1))) :=
      congrArg ((↑c⁻¹ : B p) * ·) h.symm
    _ = _ := by rw [← mul_assoc, c.inv_mul, one_mul]

/-- The normalized ordinate (Y_W/(P_4s^2(s-1))) is regular everywhere
on the actual marked Gaussian chart. -/
def gaussianNormalizedOrdinate (p : IncidenceIndex → ℂ) : B p :=
  openRoot p * (↑(gaussianOrdinateDenominator p)⁻¹ : B p)

/-- The manuscript's fixed-parameter identity already holds on the
whole actual chart, with the parameter retained as a regular unit. -/
theorem gaussianNormalizedOrdinate_sq (p : IncidenceIndex → ℂ) :
    gaussianNormalizedOrdinate p ^ 2 = (weierstrassParameterUnit p : B p) *
      gaussianUntwistedRadicand (weierstrassParameterUnit p : B p) (openBase p t)
        (openBase p (firstIncidenceProduct p)) (openBase p (secondIncidenceProduct p)) := by
  let y := openRoot p
  let d := gaussianOrdinateDenominator p
  let c := (weierstrassParameterUnit p : B p)
  let s := openBase p t
  let P := openBase p (firstIncidenceProduct p)
  let Q := openBase p (secondIncidenceProduct p)
  have hd : (d : B p) = P * s ^ 2 * (s - 1) := by
    rw [gaussianOrdinateDenominator_val, map_mul, map_mul, map_pow, map_sub, map_one]
  have hx : openBase p x = c * (d : B p) := by
    rw [gaussianOrdinateDenominator_val]
    exact (weierstrassParameterUnit_mul_denominator p).symm
  have hy' : y ^ 2 = (openBase p x) ^ 3 +
      (P * Q * (s ^ 3 * (s - 1) ^ 3)) * openBase p x := by
    change (openRoot p) ^ 2 = _
    rw [equation_in_open p, coefficient, incidenceProduct_eq_blocks]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, P, Q, s]
  exact normalizeOrdinate c s P Q (openBase p x) y d hd hx hy'

/-- Normalizing the ordinate preserves the specified covering sign. -/
theorem gaussianNormalizedOrdinate_odd (p : IncidenceIndex → ℂ) :
    gaussianWeierstrassOddAlgHom p (gaussianNormalizedOrdinate p) = -gaussianNormalizedOrdinate p := by
  let d := gaussianOrdinateDenominator p
  let f := gaussianWeierstrassOddAlgHom p
  have hd : f (d : B p) = d := by
    rw [gaussianOrdinateDenominator_val, gaussianWeierstrassOddAlgHom_base]
  have hDU : Units.map f.toMonoidHom d = d := Units.ext hd
  have hd' : f (↑d⁻¹ : B p) = (↑d⁻¹ : B p) :=
    congrArg (fun u : (B p)ˣ => (↑u⁻¹ : B p)) hDU
  change f (openRoot p * (↑d⁻¹ : B p)) = -(openRoot p * (↑d⁻¹ : B p))
  rw [map_mul, hd', gaussianWeierstrassOddAlgHom_root, map_neg]
  exact neg_mul _ _

#print axioms gaussianNormalizedOrdinate_sq
#print axioms gaussianNormalizedOrdinate_odd

end

end MumfordUpstream.GaussianWeierstrassScheme
