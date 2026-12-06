import MumfordUpstream.CubicProjectiveBaseTransition
import Mumford.CubicDivisorTransition
import Mathlib.Algebra.Polynomial.Laurent

/-! The two homogeneous equations and their Laurent transition over
an arbitrary parameter coefficient ring. -/

namespace MumfordUpstream.CubicAlgebraicEquations

open MvPolynomial Mumford.CubicDivisorTransition
open CubicProjectiveBaseTransition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {R : Type} [CommRing R]

private abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 5) R

def relativeChartCubic (A : CubicCoefficients R) (b : Bool) : P (Polynomial R) :=
  let c := (C : Polynomial R →+* P (Polynomial R)).comp Polynomial.C
  if b then infinityEquation (A.map c) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
  else finiteEquation (A.map c) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)

def relativeParameterUnit : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; norm_num
  inv_val := by rw [← LaurentPolynomial.T_add]; norm_num

def relativeCoordinateScales : Fin 5 → (LaurentPolynomial R)ˣ :=
  ![relativeParameterUnit,1,1,relativeParameterUnit,relativeParameterUnit⁻¹]

def relativeChartCubicPullback (b : Bool) : P (Polynomial R) →+* P (LaurentPolynomial R) :=
  if b then MvPolynomial.map Polynomial.toLaurent
  else (coordinateScaleGraded (relativeCoordinateScales (R := R))).toRingHom.comp
    ((MvPolynomial.map LaurentPolynomial.invert.toRingHom).comp (MvPolynomial.map Polynomial.toLaurent))

/-- The two relative forms extend the compact cubic to the same
principal ideal on the entire Laurent overlap. -/
theorem relativeChartCubic_transition (A : CubicCoefficients R) :
    C (relativeParameterUnit (R := R)).val * relativeChartCubicPullback false (relativeChartCubic A false) =
      relativeChartCubicPullback true (relativeChartCubic A true) := by
  let D := relativeCoordinateScales (R := R)
  let f : P (Polynomial R) →+* P (LaurentPolynomial R) := relativeChartCubicPullback false
  let g : P (Polynomial R) →+* P (LaurentPolynomial R) := relativeChartCubicPullback true
  let c := (C : Polynomial R →+* P (Polynomial R)).comp Polynomial.C
  let κ := (C : LaurentPolynomial R →+* P (LaurentPolynomial R)).comp LaurentPolynomial.C
  have hfC (x : R) : f (c x) = κ x := by
    change coordinateScaleGraded D (MvPolynomial.map LaurentPolynomial.invert.toRingHom
      (MvPolynomial.map Polynomial.toLaurent (C (Polynomial.C x)))) = C (LaurentPolynomial.C x)
    rw [MvPolynomial.map_C,MvPolynomial.map_C,coordinateScaleGraded_C,Polynomial.toLaurent_C]
    exact congrArg C (LaurentPolynomial.invert_C x)
  have hgC (x : R) : g (c x) = κ x := by
    change MvPolynomial.map Polynomial.toLaurent (C (Polynomial.C x)) = C (LaurentPolynomial.C x)
    rw [MvPolynomial.map_C,Polynomial.toLaurent_C]
  have hfX (i : Fin 5) : f (X i) = C (D i : LaurentPolynomial R) * X i := by
    change coordinateScaleGraded D (MvPolynomial.map LaurentPolynomial.invert.toRingHom
      (MvPolynomial.map Polynomial.toLaurent (X i))) = _
    rw [MvPolynomial.map_X,MvPolynomial.map_X,coordinateScaleGraded_X]
  have hgX (i : Fin 5) : g (X i) = X i := by
    change MvPolynomial.map (σ := Fin 5) (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R) (X i) = X i
    rw [MvPolynomial.map_X]
  have hfT : f (C Polynomial.X) = C (↑(relativeParameterUnit (R := R))⁻¹ : LaurentPolynomial R) := by
    change coordinateScaleGraded D (MvPolynomial.map LaurentPolynomial.invert.toRingHom
      (MvPolynomial.map Polynomial.toLaurent (C Polynomial.X))) = C (LaurentPolynomial.T (-1))
    rw [MvPolynomial.map_C,MvPolynomial.map_C,coordinateScaleGraded_C,Polynomial.toLaurent_X]
    exact congrArg C (LaurentPolynomial.invert_T 1)
  have hgT : g (C Polynomial.X) = C (relativeParameterUnit (R := R)).val := by
    change MvPolynomial.map (σ := Fin 5) (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R)
      (C Polynomial.X) = C (LaurentPolynomial.T 1)
    rw [MvPolynomial.map_C,Polynomial.toLaurent_X]
  have hfA : (A.map c).map f = A.map κ := by
    simp only [CubicCoefficients.map,LinearCoefficients.map,hfC]
  have hgA : (A.map c).map g = A.map κ := by
    simp only [CubicCoefficients.map,LinearCoefficients.map,hgC]
  change C (relativeParameterUnit (R := R)).val *
      f (finiteEquation (A.map c) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
    g (infinityEquation (A.map c) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4))
  rw [map_finiteEquation,map_infinityEquation,hfA,hgA,hfT,hgT]
  simp only [hfX,hgX]
  have he := equation_transition (A.map κ)
    (Units.map (C : LaurentPolynomial R →+* P (LaurentPolynomial R)).toMonoidHom (relativeParameterUnit (R := R)))
    (X 0) (X 1) (X 2) (X 3) (X 4)
  let u := relativeParameterUnit (R := R)
  have h₀ : D 0 = u := rfl
  have h₁ : D 1 = 1 := rfl
  have h₂ : D 2 = 1 := rfl
  have h₃ : D 3 = u := rfl
  have h₄ : D 4 = u⁻¹ := rfl
  have hOne : C (↑(1 : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = (1 : P (LaurentPolynomial R)) :=
    (C : LaurentPolynomial R →+* P (LaurentPolynomial R)).map_one
  rw [h₀,h₁,h₂,h₃,h₄,hOne,one_mul,one_mul]
  exact he

theorem relativeChartCubic_specializes {S : Type} [CommRing S]
    (g : R →+* S) (A : CubicCoefficients R) (b : Bool) :
    MvPolynomial.map (Polynomial.mapRingHom g) (relativeChartCubic A b) =
      relativeChartCubic (A.map g) b := by
  let f := MvPolynomial.map (σ := Fin 5) (Polynomial.mapRingHom g)
  let c := (C : Polynomial R →+* P (Polynomial R)).comp Polynomial.C
  let d := (C : Polynomial S →+* P (Polynomial S)).comp Polynomial.C
  have h (a : R) : f (c a) = d (g a) := by
    change MvPolynomial.map (Polynomial.mapRingHom g) (C (Polynomial.C a)) = C (Polynomial.C (g a))
    rw [MvPolynomial.map_C]
    exact congrArg C (Polynomial.map_C (f := g))
  have hA : (A.map c).map f = (A.map g).map d := by
    simp only [CubicCoefficients.map,LinearCoefficients.map,h]
  cases b
  · simp only [relativeChartCubic,Bool.false_eq_true,ite_false]
    rw [map_finiteEquation,hA]
    simp [d]
  · simp only [relativeChartCubic,ite_true]
    rw [map_infinityEquation,hA]
    simp [d]

#print axioms relativeChartCubic_transition
#print axioms relativeChartCubic_specializes

end
end MumfordUpstream.CubicAlgebraicEquations
