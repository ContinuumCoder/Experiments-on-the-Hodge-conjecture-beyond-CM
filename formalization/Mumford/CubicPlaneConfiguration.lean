import Mumford.CubicDivisorTransition

/-! # The plane substitution supplying the cubic coefficients -/

namespace Mumford.CubicPlaneConfiguration

open CubicDivisorTransition

universe u
variable {R : Type u} [Field R]

/-- The rows are indexed in order by the four planes numbered 5 through 8.
The columns are indexed in order by the basis numbered 1 through 4. -/
structure PlaneRows (R : Type u) where
  entries : Fin 4 → Fin 4 → R

private def ell (C : PlaneRows R) (a e : R) : R :=
  -(C.entries 1 0 * a + C.entries 1 3 * e) / C.entries 1 2

private def d₀ (C : PlaneRows R) (a b f : R) : R :=
  (C.entries 0 0 * a - C.entries 0 1 * b - C.entries 0 3 * f) / C.entries 0 2

def uCoefficients (C : PlaneRows R) : LinearCoefficients R where
  e := 0
  eBase := C.entries 0 0 / C.entries 0 2
  b := -(C.entries 0 1 / C.entries 0 2)
  f := -(C.entries 0 3 / C.entries 0 2)
  x := -(C.entries 1 3 / C.entries 1 2)
  xBase := -(C.entries 1 0 / C.entries 1 2)

def vCoefficients : LinearCoefficients R := ⟨0, 0, 0, 1, 1, 0⟩

def a6Coefficients (C : PlaneRows R) : LinearCoefficients R where
  e := 0
  eBase := -(C.entries 1 0) + C.entries 1 2 * (uCoefficients C).eBase
  b := C.entries 1 1 + C.entries 1 2 * (uCoefficients C).b
  f := C.entries 1 3 + C.entries 1 2 * (uCoefficients C).f
  x := 0
  xBase := 0

def jCoefficients (C : PlaneRows R) (j : Fin 4) : LinearCoefficients R where
  e := 0
  eBase := -(C.entries j 0) + C.entries j 2 * (uCoefficients C).eBase
  b := C.entries j 1 + C.entries j 2 * (uCoefficients C).b
  f := C.entries j 3 + C.entries j 2 * (uCoefficients C).f
  x := C.entries j 3 + C.entries j 2 * (uCoefficients C).x
  xBase := C.entries j 0 + C.entries j 2 * (uCoefficients C).xBase

def coefficients (C : PlaneRows R) (lambdaValue : R) : CubicCoefficients R where
  lambda := lambdaValue
  a5 := C.entries 0 3 + C.entries 0 2 * (uCoefficients C).x
  a5Base := C.entries 0 0 + C.entries 0 2 * (uCoefficients C).xBase
  u := uCoefficients C
  v := vCoefficients
  a6 := a6Coefficients C
  j7 := jCoefficients C 2
  j8 := jCoefficients C 3

def originalTheta (C : PlaneRows R) (lambdaValue h e b f x z : R) : R :=
  let a := h * e
  let u := x / e
  let L := ell C a e
  let D := d₀ C a b f
  let U := L * u + D
  let V := e * u + f
  let A₅ := (C.entries 0 0 * a + C.entries 0 2 * L + C.entries 0 3 * e) / e
  let A₆ := -(C.entries 1 0 * a) + C.entries 1 1 * b + C.entries 1 2 * D + C.entries 1 3 * f
  let J (j : Fin 4) := C.entries j 0 * a * (u - 1) + C.entries j 1 * b + C.entries j 2 * U + C.entries j 3 * V
  e * z ^ 2 - lambdaValue * h * b * U * V - A₅ * A₆ * J 2 * J 3

theorem finiteEquation_of_plane_substitution (C : PlaneRows R) (lambdaValue h e b f x z : R) (he : e ≠ 0) :
    finiteEquation (coefficients C lambdaValue) h e b f x z = originalTheta C lambdaValue h e b f x z := by
  let a := h * e
  let u := x / e
  let L := ell C a e
  let D := d₀ C a b f
  let U := L * u + D
  let V := e * u + f
  have hx : e * (x * e⁻¹) = x := by
    calc
      _ = x * (e * e⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ he, mul_one]
  have hU : finiteLinear (uCoefficients C) h e b f x = U := by
    dsimp [U, L, D, a, u, finiteLinear, uCoefficients, ell, d₀]
    simp only [div_eq_mul_inv]
    calc
      _ = -((C.entries 1 0 * h + C.entries 1 3) * (C.entries 1 2)⁻¹ * x) +
          (C.entries 0 0 * (h * e) - C.entries 0 1 * b - C.entries 0 3 * f) * (C.entries 0 2)⁻¹ := by ring
      _ = _ := by
        have hm := mul_inv_cancel₀ he
        rw [← one_mul (-((C.entries 1 0 * h + C.entries 1 3) * (C.entries 1 2)⁻¹ * x)), ← hm]
        ring
  have hV : finiteLinear (vCoefficients (R := R)) h e b f x = V := by
    simp [finiteLinear, vCoefficients, V, u, div_eq_mul_inv, hx, add_comm]
  have hA₅ : (coefficients C lambdaValue).a5 + (coefficients C lambdaValue).a5Base * h =
      (C.entries 0 0 * a + C.entries 0 2 * L + C.entries 0 3 * e) / e := by
    dsimp [coefficients, uCoefficients, a, L, ell]
    simp only [div_eq_mul_inv]
    have hm := mul_inv_cancel₀ he
    rw [← one_mul ((C.entries 0 3 + C.entries 0 2 * -(C.entries 1 3 * (C.entries 1 2)⁻¹)) +
        (C.entries 0 0 + C.entries 0 2 * -(C.entries 1 0 * (C.entries 1 2)⁻¹)) * h), ← hm]
    ring
  have hA₆ : finiteLinear (a6Coefficients C) h e b f x =
      -(C.entries 1 0 * a) + C.entries 1 1 * b + C.entries 1 2 * D + C.entries 1 3 * f := by
    simp only [a6Coefficients, uCoefficients, finiteLinear, a, D, d₀, div_eq_mul_inv]
    ring
  have hJ (j : Fin 4) : finiteLinear (jCoefficients C j) h e b f x =
      C.entries j 0 * a * (u - 1) + C.entries j 1 * b + C.entries j 2 * U + C.entries j 3 * V := by
    rw [← hU, ← hV]
    dsimp [jCoefficients, uCoefficients, vCoefficients, finiteLinear, a, u]
    simp only [div_eq_mul_inv]
    have hax : C.entries j 0 * (h * e) * (x * e⁻¹ - 1) = C.entries j 0 * h * (x - e) := by
      calc
        _ = C.entries j 0 * h * (e * (x * e⁻¹) - e) := by ring
        _ = _ := congrArg (fun y => C.entries j 0 * h * (y - e)) hx
    rw [hax]
    ring
  change e * z ^ 2 - lambdaValue * h * b * finiteLinear (uCoefficients C) h e b f x *
      finiteLinear (vCoefficients (R := R)) h e b f x -
      ((coefficients C lambdaValue).a5 + (coefficients C lambdaValue).a5Base * h) * finiteLinear (a6Coefficients C) h e b f x *
        finiteLinear (jCoefficients C 2) h e b f x * finiteLinear (jCoefficients C 3) h e b f x = _
  rw [hU, hV, hA₅, hA₆, hJ, hJ]
  rfl

#print axioms finiteEquation_of_plane_substitution

end Mumford.CubicPlaneConfiguration
