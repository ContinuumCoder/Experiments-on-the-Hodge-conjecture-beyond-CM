import Mumford.CubicDivisorTransition
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The third intersection with a tangent line to the finite cubic chart. -/

namespace Mumford.CubicDivisorTransition

section Ring

variable {R : Type*} [CommRing R]

/-- Directional part of a finite linear form in the chart `e = 1`. -/
def finiteDirection (L : LinearCoefficients R) (h db df dx : R) : R :=
  finiteLinear L h 0 db df dx

theorem finiteLinear_line (L : LinearCoefficients R) (h f x db df dx t : R) :
    finiteLinear L h 1 (t * db) (f + t * df) (x + t * dx) =
      finiteLinear L h 1 0 f x + t * finiteDirection L h db df dx := by
  simp only [finiteDirection,finiteLinear]
  ring

/-- Linear coefficient in the chart at a point of the line `b = a₆ = z = 0`. -/
def tangentLinear (A : CubicCoefficients R) (h f x db df dx : R) : R :=
  -(A.lambda * h * db * finiteLinear A.u h 1 0 f x * finiteLinear A.v h 1 0 f x) -
    (A.a5 + A.a5Base * h) * finiteDirection A.a6 h db df dx *
      finiteLinear A.j7 h 1 0 f x * finiteLinear A.j8 h 1 0 f x

/-- The quadratic part of the tangent line in the actual equation. -/
def tangentQuadratic (A : CubicCoefficients R) (h f x db df dx dz : R) : R :=
  dz ^ 2 - A.lambda * h * db *
      (finiteDirection A.u h db df dx * finiteLinear A.v h 1 0 f x +
        finiteLinear A.u h 1 0 f x * finiteDirection A.v h db df dx) -
    (A.a5 + A.a5Base * h) * finiteDirection A.a6 h db df dx *
      (finiteDirection A.j7 h db df dx * finiteLinear A.j8 h 1 0 f x +
        finiteLinear A.j7 h 1 0 f x * finiteDirection A.j8 h db df dx)

/-- The cubic part is the original homogeneous equation on `e = 0`. -/
theorem finiteEquation_line_at_a6 (A : CubicCoefficients R) (h f x db df dx dz t : R)
    (hp : finiteLinear A.a6 h 1 0 f x = 0) :
    finiteEquation A h 1 (t * db) (f + t * df) (x + t * dx) (t * dz) =
      t * tangentLinear A h f x db df dx + t ^ 2 * tangentQuadratic A h f x db df dx dz +
        t ^ 3 * finiteEquation A h 0 db df dx dz := by
  unfold finiteEquation
  simp only [finiteLinear_line,hp,zero_add,one_mul,zero_mul,zero_sub]
  unfold tangentLinear tangentQuadratic finiteDirection
  ring

theorem finiteEquation_direction_scale (A : CubicCoefficients R) (h b f x z s : R) :
    finiteEquation A h 0 (s*b) (s*f) (s*x) (s*z) = s^3 * finiteEquation A h 0 b f x z := by
  simp only [finiteEquation,finiteLinear]
  ring

theorem tangentQuadratic_direction_scale (A : CubicCoefficients R) (h f x db df dx dz s : R) :
    tangentQuadratic A h f x (s*db) (s*df) (s*dx) (s*dz) =
      s^2 * tangentQuadratic A h f x db df dx dz := by
  simp only [tangentQuadratic,finiteDirection,finiteLinear]
  ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- A point on the line cut out by `b = a₆ = z = 0` in the chart. -/
def tangentBaseF (A : CubicCoefficients K) (h x : K) : K :=
  -finiteLinear A.a6 h 1 0 0 x / A.a6.f

theorem tangentBaseF_a6 (A : CubicCoefficients K) (h x : K) (ha : A.a6.f ≠ 0) :
    finiteLinear A.a6 h 1 0 (tangentBaseF A h x) x = 0 := by
  unfold tangentBaseF finiteLinear
  field_simp
  ring

/-- The two coefficients of the tangent condition along the line. -/
def tangentCoefficientB (A : CubicCoefficients K) (h f x : K) : K :=
  A.lambda * h * finiteLinear A.u h 1 0 f x * finiteLinear A.v h 1 0 f x

def tangentCoefficientA6 (A : CubicCoefficients K) (h f x : K) : K :=
  (A.a5 + A.a5Base * h) * finiteLinear A.j7 h 1 0 f x * finiteLinear A.j8 h 1 0 f x

/-- The `f` component of the tangent direction having `b` component one. -/
def tangentDirectionF (A : CubicCoefficients K) (h f x dx : K) : K :=
  (-finiteDirection A.a6 h 1 0 dx - tangentCoefficientB A h f x / tangentCoefficientA6 A h f x) / A.a6.f

theorem tangentDirectionF_tangent (A : CubicCoefficients K) (h f x dx : K)
    (ha : A.a6.f ≠ 0) (hj : tangentCoefficientA6 A h f x ≠ 0) :
    tangentLinear A h f x 1 (tangentDirectionF A h f x dx) dx = 0 := by
  unfold tangentDirectionF
  have hw (s : K) : finiteDirection A.a6 h 1 s dx = finiteDirection A.a6 h 1 0 dx + A.a6.f * s := by
    unfold finiteDirection finiteLinear
    ring
  rw [tangentLinear, hw]
  simp only [mul_one]
  change -tangentCoefficientB A h f x - _ * _ * _ * _ = 0
  rw [show (A.a5 + A.a5Base * h) * _ * finiteLinear A.j7 h 1 0 f x * finiteLinear A.j8 h 1 0 f x =
    (finiteDirection A.a6 h 1 0 dx + A.a6.f *
      ((-finiteDirection A.a6 h 1 0 dx - tangentCoefficientB A h f x / tangentCoefficientA6 A h f x) / A.a6.f)) *
        tangentCoefficientA6 A h f x by unfold tangentCoefficientA6; ring]
  field_simp
  <;> ring

/-- The affine displacement to the third point, with both homogeneous
coefficients retained in the original finite chart. -/
def tangentThirdDisplacement (A : CubicCoefficients K) (h f x df dx dz : K) : K :=
  -tangentQuadratic A h f x 1 df dx dz / finiteEquation A h 0 1 df dx dz

theorem tangentThird_onCubic (A : CubicCoefficients K) (h f x df dx dz : K)
    (hp : finiteLinear A.a6 h 1 0 f x = 0) (ht : tangentLinear A h f x 1 df dx = 0)
    (hc : finiteEquation A h 0 1 df dx dz ≠ 0) :
    let s := tangentThirdDisplacement A h f x df dx dz
    finiteEquation A h 1 s (f + s * df) (x + s * dx) (s * dz) = 0 := by
  let s := tangentThirdDisplacement A h f x df dx dz
  have hl := finiteEquation_line_at_a6 A h f x 1 df dx dz s hp
  rw [mul_one] at hl
  change finiteEquation A h 1 s (f+s*df) (x+s*dx) (s*dz) = 0
  rw [hl,ht]
  dsimp [s,tangentThirdDisplacement]
  field_simp
  <;> ring

/-- Recover the line parameters from a point lying in the tangent hyperplane.
The nonzero cubic coefficient excludes a line contained in the cubic. -/
theorem recover_tangentThird (A : CubicCoefficients K) (h t b f x z : K)
    (ha : A.a6.f ≠ 0) (hb : b ≠ 0)
    (hj : tangentCoefficientA6 A h (tangentBaseF A h t) t ≠ 0)
    (heq : finiteEquation A h 1 b f x z = 0)
    (ht : tangentCoefficientB A h (tangentBaseF A h t) t * b +
      tangentCoefficientA6 A h (tangentBaseF A h t) t * finiteLinear A.a6 h 1 b f x = 0)
    (hc : finiteEquation A h 0 b (f - tangentBaseF A h t) (x - t) z ≠ 0) :
    let r := (x-t)/b
    let s := z/b
    let u := tangentBaseF A h t
    let d := tangentDirectionF A h u t r
    let k := tangentThirdDisplacement A h u t d r s
    finiteEquation A h 0 1 d r s ≠ 0 ∧ k = b ∧ u + k*d = f ∧ t + k*r = x ∧ k*s = z := by
  let u := tangentBaseF A h t
  let r := (x-t)/b
  let s := z/b
  let d₀ := (f-u)/b
  let d := tangentDirectionF A h u t r
  have hu : finiteLinear A.a6 h 1 0 u t = 0 := tangentBaseF_a6 A h t ha
  have hf : u+b*d₀ = f := by dsimp [d₀]; field_simp [hb]; ring
  have hx : t+b*r = x := by dsimp [r]; field_simp [hb]; ring
  have hz : b*s = z := by dsimp [s]; field_simp [hb]
  have hA6 : finiteLinear A.a6 h 1 b f x = b*finiteDirection A.a6 h 1 d₀ r := by
    have hl := finiteLinear_line A.a6 h u t 1 d₀ r b
    rwa [mul_one,hf,hx,hu,zero_add] at hl
  have he : tangentLinear A h u t 1 d₀ r = 0 := by
    change tangentCoefficientB A h u t * b + tangentCoefficientA6 A h u t *
      finiteLinear A.a6 h 1 b f x = 0 at ht
    rw [hA6] at ht
    have hn : -tangentLinear A h u t 1 d₀ r * b = 0 := by
      calc
        _ = tangentCoefficientB A h u t * b + tangentCoefficientA6 A h u t *
              (b*finiteDirection A.a6 h 1 d₀ r) := by
          simp only [tangentLinear,tangentCoefficientB,tangentCoefficientA6,mul_one]
          ring
        _ = 0 := ht
    exact neg_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hb)
  have hd : d₀ = d := by
    have hd' := tangentDirectionF_tangent A h u t r ha hj
    change tangentLinear A h u t 1 d r = 0 at hd'
    have h : (d₀-d) * (A.a6.f * tangentCoefficientA6 A h u t) = 0 := by
      calc
        _ = tangentLinear A h u t 1 d r - tangentLinear A h u t 1 d₀ r := by
          simp only [tangentLinear,tangentCoefficientA6,finiteDirection,finiteLinear]
          ring
        _ = 0 := by rw [hd',he,sub_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero ha hj))
  rw [hd] at hf he
  have hγ : finiteEquation A h 0 1 d r s ≠ 0 := by
    intro hn
    apply hc
    have H := finiteEquation_direction_scale A h 1 d r s b
    have hf' : b*d = f-u := by linear_combination hf
    have hx' : b*r = x-t := by linear_combination hx
    simpa only [mul_one,hf',hx',hz,hn,mul_zero] using H
  let k := tangentThirdDisplacement A h u t d r s
  have hk : k = b := by
    have hh := finiteEquation_line_at_a6 A h u t 1 d r s b hu
    rw [mul_one,hf,hx,hz,heq,he,mul_zero,zero_add] at hh
    have hl : b^2 * (tangentQuadratic A h u t 1 d r s + b*finiteEquation A h 0 1 d r s) = 0 := by
      calc
        _ = b^2*tangentQuadratic A h u t 1 d r s + b^3*finiteEquation A h 0 1 d r s := by ring
        _ = 0 := hh.symm
    have hm := (mul_eq_zero.mp hl).resolve_left (pow_ne_zero _ hb)
    change -tangentQuadratic A h u t 1 d r s / finiteEquation A h 0 1 d r s = b
    apply (div_eq_iff hγ).mpr
    linear_combination -hm
  change _ ∧ k = b ∧ u+k*d = f ∧ t+k*r = x ∧ k*s = z
  exact ⟨hγ,hk,hk.symm ▸ hf,hk.symm ▸ hx,hk.symm ▸ hz⟩

#print axioms finiteEquation_line_at_a6
#print axioms tangentDirectionF_tangent
#print axioms tangentThird_onCubic
#print axioms recover_tangentThird

end Field
end Mumford.CubicDivisorTransition
