import Mathlib

/-!
# The finite cubic chart and its two local quartics in Lemma 2.2

The witness configuration uses (\lambda=8). Multiplying the printed equation
by 150 clears the denominators. Expanding along a line through each point
isolates the cubic term and the entire quartic term over an arbitrary
commutative ring.
-/

namespace Mumford.Cubic

section FiniteChart

/-- The finite-chart equation multiplied by 150. -/
def scaledCubicEquation {R : Type*} [CommRing R] (h e b f x z : R) : R :=
  150 * e * z ^ 2 -
    40 * h * b * ((15 - 6 * h) * x + 20 * (b + f) + 5 * e * h) * (x + f) -
    (h + 5) * (5 * b + 2 * e * h - 10 * f) *
      (-(2 * h + 5) * x + 12 * b + 5 * e * h - 20 * f) *
      (-(16 * h + 35) * x + 70 * b + 30 * e * h - 105 * f)

noncomputable section

/-- The finite-chart equation `Θ` in the witness configuration. -/
def finiteCubicEquation (h e b f x z : ℚ) : ℚ :=
  let u := (1 / 2 - h / 5) * x + 2 * (b + f) / 3 + e * h / 6
  let v := x + f
  let a5 := 1 + h / 5
  let a6 := (5 * b + 2 * e * h - 10 * f) / 3
  let j7 := -(h + 5 / 2) * x + 6 * b + 5 * e * h / 2 - 10 * f
  let j8 := -(16 * h / 5 + 7) * x + 14 * b + 6 * e * h - 21 * f
  e * z ^ 2 - 8 * h * b * u * v - a5 * a6 * j7 * j8

theorem scaledCubicEquation_eq (h e b f x z : ℚ) :
    scaledCubicEquation h e b f x z = 150 * finiteCubicEquation h e b f x z := by
  unfold scaledCubicEquation finiteCubicEquation
  ring

end

end FiniteChart

/-- Coordinates in the affine chart `e=1,z=0` after translation to a point. -/
@[ext] structure Direction (R : Type*) where
  h : R
  b : R
  f : R
  x : R

/-- Coordinates `p,q,r,t` of the local Newton calculation. -/
@[ext] structure NewtonCoordinates (R : Type*) where
  p : R
  q : R
  r : R
  t : R

section LocalExpansion

variable {R : Type*} [CommRing R]

def localForms0 (d : Direction R) : NewtonCoordinates R :=
  let p := 5 * d.b - 10 * d.f + 2 * d.h
  let q := -5 * d.x + 12 * d.b - 20 * d.f + 5 * d.h
  let r := -7 * d.x + 14 * d.b - 21 * d.f + 6 * d.h
  ⟨p, q, r, d.h + p + q + r⟩

def localForms1 (d : Direction R) : NewtonCoordinates R :=
  let p := d.x + d.f
  let q := d.b
  let r := 45 * d.x + 20 * d.b + 20 * d.f - d.h
  ⟨p, q, r, d.h + p + q + r⟩

/-- The inverse coordinate change at `o₀`, with denominator 35. -/
def inverseNumerator0 (c : NewtonCoordinates R) : Direction R :=
  ⟨35 * (-c.p - c.q - c.r + c.t),
    55 * c.p - 50 * c.q + 70 * c.r - 20 * c.t,
    17 * c.p - 32 * c.q + 28 * c.r - 3 * c.t,
    29 * c.p - 34 * c.q + 21 * c.r - c.t⟩

/-- The inverse coordinate change at `o₁`, with denominator 25. -/
def inverseNumerator1 (c : NewtonCoordinates R) : Direction R :=
  ⟨25 * (-c.p - c.q - c.r + c.t), 25 * c.q,
    46 * c.p + 21 * c.q - c.t, -21 * c.p - 21 * c.q + c.t⟩

def scaleDirection (a : R) (d : Direction R) : Direction R :=
  ⟨a * d.h, a * d.b, a * d.f, a * d.x⟩

def scaleForms (a : R) (c : NewtonCoordinates R) : NewtonCoordinates R :=
  ⟨a * c.p, a * c.q, a * c.r, a * c.t⟩

theorem localForms0_inverseNumerator (a : R) (c : NewtonCoordinates R) :
    localForms0 (scaleDirection a (inverseNumerator0 c)) = scaleForms (35 * a) c := by
  apply NewtonCoordinates.ext
  all_goals simp only [localForms0, scaleDirection, inverseNumerator0, scaleForms]
  all_goals ring

theorem localForms1_inverseNumerator (a : R) (c : NewtonCoordinates R) :
    localForms1 (scaleDirection a (inverseNumerator1 c)) = scaleForms (25 * a) c := by
  apply NewtonCoordinates.ext
  all_goals simp only [localForms1, scaleDirection, inverseNumerator1, scaleForms]
  all_goals ring

theorem inverseNumerator0_localForms (a : R) (d : Direction R) :
    scaleDirection a (inverseNumerator0 (localForms0 d)) = scaleDirection (35 * a) d := by
  apply Direction.ext
  all_goals simp only [localForms0, scaleDirection, inverseNumerator0]
  all_goals ring

theorem inverseNumerator1_localForms (a : R) (d : Direction R) :
    scaleDirection a (inverseNumerator1 (localForms1 d)) = scaleDirection (25 * a) d := by
  apply Direction.ext
  all_goals simp only [localForms1, scaleDirection, inverseNumerator1]
  all_goals ring

/-- The quartic homogeneous part of the scaled equation at `o₀`. -/
def scaledQuartic0 (d : Direction R) : R :=
  let c := localForms0 d
  let u := d.h * d.x
  (-40) * d.h * d.b * (15 * d.x + 20 * (d.b + d.f) + 5 * d.h) * (d.x + d.f) -
    5 * d.h * c.p * c.q * c.r + 50 * c.p * u * c.r + 80 * c.p * c.q * u

/-- The quartic homogeneous part of the scaled equation at `o₁`. -/
def scaledQuartic1 (d : Direction R) : R :=
  let c := localForms1 d
  let j7 := 5 * d.x + 12 * d.b + 3 * d.h - 20 * d.f
  let j8 := 45 * d.x + 70 * d.b + 14 * d.h - 105 * d.f
  (-40) * d.h * c.q * c.p * c.r - 1200 * c.q * c.p * d.h * d.x -
    d.h * (5 * d.b + 2 * d.h - 10 * d.f) * j7 * j8

private def remainingTerms0 (s : R) (d : Direction R) : R :=
  let c := localForms0 d
  let u := d.h * d.x
  240 * d.h * d.b * u * (d.x + d.f) +
    c.p * (d.h * (16 * c.q * u + 10 * u * c.r) - 160 * u ^ 2 - 32 * s * d.h * u ^ 2)

private def remainingTerms1 (s : R) (d : Direction R) : R :=
  let c := localForms1 d
  let u := d.h * d.x
  let j7 := 5 * d.x + 12 * d.b + 3 * d.h - 20 * d.f
  let j8 := 45 * d.x + 70 * d.b + 14 * d.h - 105 * d.f
  240 * d.h * d.b * u * c.p +
    d.h * (5 * d.b + 2 * d.h - 10 * d.f) * (16 * j7 * u + 2 * u * j8 - 32 * s * u ^ 2)

theorem expansion_at_o0 (s : R) (d : Direction R) :
    let c := localForms0 d
    scaledCubicEquation (s * d.h) 1 (s * d.b) (s * d.f) (s * d.x) 0 =
      s ^ 3 * (-25 * c.p * c.q * c.r) + s ^ 4 * scaledQuartic0 d + s ^ 5 * remainingTerms0 s d := by
  simp only [scaledCubicEquation, localForms0, scaledQuartic0, remainingTerms0]
  ring

theorem expansion_at_o1 (s : R) (d : Direction R) :
    let c := localForms1 d
    scaledCubicEquation (-5 + s * d.h) 1 (s * d.b) (-1 + s * d.f) (1 + s * d.x) 0 =
      s ^ 3 * (200 * c.p * c.q * c.r) + s ^ 4 * scaledQuartic1 d + s ^ 5 * remainingTerms1 s d := by
  simp only [scaledCubicEquation, localForms1, scaledQuartic1, remainingTerms1]
  ring

end LocalExpansion

end Mumford.Cubic
