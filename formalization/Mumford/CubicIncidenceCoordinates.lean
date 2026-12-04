import Mumford.CubicIncidencePencil
import Mumford.CubicJacobian

/-!
# The change to the incidence coordinates

The four incidence coordinates are multiplied by 30 to make the
substitution integral. Inverting the substitution uses only the
units (5,30,s,s-1), which are also units on first-order lifts from the
open (s\ne 0,1).
-/

namespace Mumford.Cubic

noncomputable section

section CoordinateEquations

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coordinates (x_1,x_2,x_3,x_4), scaled by 30, in order (a,b,e,f). -/
def incidenceCoordinates (s : R) (v : Fin 4 → R) : Fin 4 → R :=
  ![30 * (s - 1) * v 0, 30 * v 1, (15 * v 2 - 6 * v 0) * s + 20 * (v 1 + v 3) + 5 * v 0,
    30 * (s * v 2 + v 3)]

/-- The inverse expressed in terms of the inverses of (30,5,s,s-1). -/
def inverseIncidenceCoordinates (s i30 i5 is is1 : R) (y : Fin 4 → R) : Fin 4 → R :=
  let a := y 0 * i30 * is1
  let b := y 1 * i30
  let e := ((5 - 6 * s) * a + 20 * (b + y 3 * i30) - y 2) * i5 * is
  let f := y 3 * i30 - s * e
  ![a, b, e, f]

theorem incidenceCoordinates_inverse (s i30 i5 is is1 : R) (y : Fin 4 → R)
    (h30 : (30 : R) * i30 = 1) (h5 : (5 : R) * i5 = 1)
    (hs : s * is = 1) (hs1 : (s - 1) * is1 = 1) :
    incidenceCoordinates s (inverseIncidenceCoordinates s i30 i5 is is1 y) = y := by
  let a := y 0 * i30 * is1
  let b := y 1 * i30
  let u := (5 - 6 * s) * a + 20 * (b + y 3 * i30) - y 2
  funext i
  fin_cases i
  · change 30 * (s - 1) * a = y 0
    dsimp only [a]
    linear_combination (s - 1) * is1 * y 0 * h30 + y 0 * hs1
  · change 30 * b = y 1
    dsimp only [b]
    linear_combination y 1 * h30
  · change (15 * (u * i5 * is) - 6 * a) * s +
      20 * (b + (y 3 * i30 - s * (u * i5 * is))) + 5 * a = y 2
    calc
      _ = y 2 + u - (5 * i5) * (s * is) * u := by simp only [u]; ring
      _ = y 2 := by rw [h5, hs]; ring
  · change 30 * (s * (u * i5 * is) + (y 3 * i30 - s * (u * i5 * is))) = y 3
    linear_combination y 3 * h30

theorem inverseIncidenceCoordinates_map (i : R →+* S) (s i30 i5 is is1 : R) (y : Fin 4 → R) :
    i ∘ inverseIncidenceCoordinates s i30 i5 is is1 y =
      inverseIncidenceCoordinates (i s) (i i30) (i i5) (i is) (i is1) (i ∘ y) := by
  funext j
  fin_cases j <;> simp [inverseIncidenceCoordinates, map_ofNat]

theorem incidencePencilEquation_pullback (s h e b f : R) :
    incidencePencilEquation s (incidenceCoordinates s ![h * e, b, e, f]) =
      -5400 * e * s * (s - 1) * scaledCubicEquation h e b f (s * e) 0 := by
  simp [incidencePencilEquation, incidenceProduct, incidenceCoordinates, witnessIncidence,
    incidenceRow, Fin.prod_univ_succ, Fin.sum_univ_succ, scaledCubicEquation]
  ring

end CoordinateEquations

section CharacteristicZero

variable {K : Type*} [Field K] [CharZero K]

theorem inverseIncidenceCoordinates_leftInverse
    (s : K) (hs : s ≠ 0) (hs1 : s ≠ 1) (v : Fin 4 → K) :
    inverseIncidenceCoordinates s (30 : K)⁻¹ (5 : K)⁻¹ s⁻¹ (s - 1)⁻¹
      (incidenceCoordinates s v) = v := by
  have hn := sub_ne_zero.mpr hs1
  funext j
  fin_cases j <;> simp [inverseIncidenceCoordinates, incidenceCoordinates] <;>
    field_simp <;> ring

end CharacteristicZero

end

end Mumford.Cubic
