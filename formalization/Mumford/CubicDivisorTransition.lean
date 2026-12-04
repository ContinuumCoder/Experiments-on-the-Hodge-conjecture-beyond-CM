import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

/-! # The regular equations defining the cubic on the two base charts -/

namespace Mumford.CubicDivisorTransition

universe u

structure LinearCoefficients (R : Type u) where
  e : R
  eBase : R
  b : R
  f : R
  x : R
  xBase : R

structure CubicCoefficients (R : Type u) where
  lambda : R
  a5 : R
  a5Base : R
  u : LinearCoefficients R
  v : LinearCoefficients R
  a6 : LinearCoefficients R
  j7 : LinearCoefficients R
  j8 : LinearCoefficients R

variable {R : Type u} [CommRing R]

def LinearCoefficients.map {S : Type*} (L : LinearCoefficients R) (f : R → S) : LinearCoefficients S :=
  ⟨f L.e, f L.eBase, f L.b, f L.f, f L.x, f L.xBase⟩

def CubicCoefficients.map {S : Type*} (A : CubicCoefficients R) (f : R → S) : CubicCoefficients S :=
  ⟨f A.lambda, f A.a5, f A.a5Base, A.u.map f, A.v.map f, A.a6.map f, A.j7.map f, A.j8.map f⟩

def finiteLinear (L : LinearCoefficients R) (h e b f x : R) : R :=
  (L.e + L.eBase * h) * e + L.b * b + L.f * f + (L.x + L.xBase * h) * x

def infinityLinear (L : LinearCoefficients R) (k e b f x : R) : R :=
  (L.e * k + L.eBase) * e + L.b * b + L.f * f + (L.x * k + L.xBase) * x

def finiteEquation (A : CubicCoefficients R) (h e b f x z : R) : R :=
  e * z ^ 2 - A.lambda * h * b * finiteLinear A.u h e b f x * finiteLinear A.v h e b f x -
    (A.a5 + A.a5Base * h) * finiteLinear A.a6 h e b f x *
      finiteLinear A.j7 h e b f x * finiteLinear A.j8 h e b f x

def infinityEquation (A : CubicCoefficients R) (k e b f x z : R) : R :=
  e * z ^ 2 - A.lambda * b * infinityLinear A.u k e b f x * infinityLinear A.v k e b f x -
    (A.a5 * k + A.a5Base) * infinityLinear A.a6 k e b f x *
      infinityLinear A.j7 k e b f x * infinityLinear A.j8 k e b f x

variable {S : Type*} [CommRing S]

theorem map_finiteEquation (g : R →+* S) (A : CubicCoefficients R) (h e b f x z : R) :
    g (finiteEquation A h e b f x z) = finiteEquation (A.map g) (g h) (g e) (g b) (g f) (g x) (g z) := by
  simp only [finiteEquation, finiteLinear, map_sub, map_add, map_mul, map_pow, CubicCoefficients.map,
    LinearCoefficients.map]

theorem map_infinityEquation (g : R →+* S) (A : CubicCoefficients R) (k e b f x z : R) :
    g (infinityEquation A k e b f x z) = infinityEquation (A.map g) (g k) (g e) (g b) (g f) (g x) (g z) := by
  simp only [infinityEquation, infinityLinear, map_sub, map_add, map_mul, map_pow, CubicCoefficients.map,
    LinearCoefficients.map]

private theorem linear_factor (k : Rˣ) (a b e : R) :
    (a + b * (↑k⁻¹ : R)) * ((k : R) * e) = (a * (k : R) + b) * e := by
  rw [← mul_assoc, add_mul, mul_assoc b, Units.inv_mul, mul_one]

theorem finiteLinear_transition (L : LinearCoefficients R) (k : Rˣ) (e b f x : R) :
    finiteLinear L (↑k⁻¹ : R) ((k : R) * e) b f ((k : R) * x) = infinityLinear L k e b f x := by
  simp only [finiteLinear, infinityLinear, linear_factor]

/-- The second chart equation is the pullback of the first multiplied by the base unit. -/
theorem equation_transition (A : CubicCoefficients R) (k : Rˣ) (e b f x z : R) :
    (k : R) * finiteEquation A (↑k⁻¹ : R) ((k : R) * e) b f ((k : R) * x) ((↑k⁻¹ : R) * z) =
      infinityEquation A k e b f x z := by
  have hk : (k : R) * (↑k⁻¹ : R) = 1 := k.mul_inv
  have h₀ : (k : R) * ((k : R) * e * ((↑k⁻¹ : R) * z) ^ 2) = e * z ^ 2 := by
    calc
      _ = ((k : R) * (↑k⁻¹ : R)) ^ 2 * (e * z ^ 2) := by ring
      _ = _ := by rw [hk, one_pow, one_mul]
  rw [finiteEquation, infinityEquation, mul_sub, mul_sub, h₀]
  simp only [finiteLinear_transition]
  have h₁ : (k : R) * (A.lambda * (↑k⁻¹ : R) * b *
      infinityLinear A.u (k : R) e b f x * infinityLinear A.v (k : R) e b f x) =
      A.lambda * b * infinityLinear A.u (k : R) e b f x * infinityLinear A.v (k : R) e b f x := by
    calc
      _ = ((k : R) * (↑k⁻¹ : R)) *
          (A.lambda * b * infinityLinear A.u (k : R) e b f x * infinityLinear A.v (k : R) e b f x) := by ring
      _ = _ := by rw [hk, one_mul]
  rw [h₁]
  congr 1
  calc
    _ = ((k : R) * (A.a5 + A.a5Base * (↑k⁻¹ : R))) *
        infinityLinear A.a6 (k : R) e b f x *
        infinityLinear A.j7 (k : R) e b f x *
        infinityLinear A.j8 (k : R) e b f x := by ring
    _ = _ := by rw [mul_add, mul_comm (k : R) A.a5, mul_left_comm (k : R) A.a5Base (↑k⁻¹ : R), hk, mul_one]

#print axioms equation_transition

end Mumford.CubicDivisorTransition
