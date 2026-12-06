import MumfordUpstream.CubicRelativeProjectiveForms
import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.CubicRelativeNewtonCenter

/-! The degree-zero affine chart has the original five polynomial coordinates over the parameter ring. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicEquations Mumford.CubicDivisorTransition Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.SheafCohomology.Projective SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

def relativeAffinePolynomialEquiv (R : Type) [CommRing R] :
    RelativeNewtonCoordinates R ≃ₐ[R] MvPolynomial WitnessFibreIndex (Polynomial R) :=
  (renameEquiv R witnessAffineIndex).trans (optionEquivRight R WitnessFibreIndex)

theorem relativeAffinePolynomialEquiv_base (R : Type) [CommRing R] :
    relativeAffinePolynomialEquiv R (X 0) = C Polynomial.X := by
  simp [relativeAffinePolynomialEquiv,witnessAffineIndex]

theorem relativeAffinePolynomialEquiv_fibre (R : Type) [CommRing R] (i : Fin 5) (hi : i ≠ 0) :
    relativeAffinePolynomialEquiv R (X i) = X ⟨i,hi⟩ := by
  simp [relativeAffinePolynomialEquiv,witnessAffineIndex,hi]

theorem relativeAffinePolynomialEquiv_constant (R : Type) [CommRing R] (c : R) :
    relativeAffinePolynomialEquiv R (C c) = C (Polynomial.C c) :=
  AlgEquiv.commutes (relativeAffinePolynomialEquiv R) c

theorem relativeAffinePolynomialEquiv_natural {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (relativeAffinePolynomialEquiv S).toRingHom.comp (MvPolynomial.map f) =
      (MvPolynomial.map (Polynomial.mapRingHom f)).comp (relativeAffinePolynomialEquiv R).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change relativeAffinePolynomialEquiv S (MvPolynomial.map f (C c)) =
      MvPolynomial.map (Polynomial.mapRingHom f) (relativeAffinePolynomialEquiv R (C c))
    rw [MvPolynomial.map_C,relativeAffinePolynomialEquiv_constant,relativeAffinePolynomialEquiv_constant,MvPolynomial.map_C]
    change C (Polynomial.C (f c)) = C (Polynomial.map f (Polynomial.C c))
    rw [Polynomial.map_C]
  · intro i
    change relativeAffinePolynomialEquiv S (MvPolynomial.map f (X i)) =
      MvPolynomial.map (Polynomial.mapRingHom f) (relativeAffinePolynomialEquiv R (X i))
    rw [MvPolynomial.map_X]
    by_cases hi : i = 0
    · subst i
      rw [relativeAffinePolynomialEquiv_base,relativeAffinePolynomialEquiv_base,map_C]
      change C (Polynomial.X : Polynomial S) = C (Polynomial.map f (Polynomial.X : Polynomial R))
      rw [Polynomial.map_X]
    · rw [relativeAffinePolynomialEquiv_fibre _ _ hi,relativeAffinePolynomialEquiv_fibre _ _ hi,map_X]

variable {R : Type} [CommRing R]

/-- Dehomogenizing the relative finite chart recovers the exact equation
used in the affine correction at the two sections. -/
theorem relativeFiniteCubicEquation_formula (A : CubicCoefficients R) :
    (relativeAffinePolynomialEquiv R).symm (dehomogenizeAux (Polynomial R) (0 : Fin 5) (relativeChartCubicForm A false)) =
      finiteEquation (A.map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4) := by
  apply (relativeAffinePolynomialEquiv R).injective
  rw [AlgEquiv.apply_symm_apply]
  change dehomogenizeAux (Polynomial R) 0 (finiteEquation (A.map (C.comp Polynomial.C)) (C Polynomial.X)
    (X 0) (X 1) (X 2) (X 3) (X 4)) = (relativeAffinePolynomialEquiv R).toRingHom
      (finiteEquation (A.map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4))
  rw [map_finiteEquation,map_finiteEquation]
  have hEq : ((A.map (C.comp Polynomial.C)).map (dehomogenizeAux (Polynomial R) (0 : Fin 5))) =
      (A.map C).map (relativeAffinePolynomialEquiv R).toRingHom := by
    have hn (a : R) : (relativeAffinePolynomialEquiv R).toRingHom (C a) = C (Polynomial.C a) :=
      relativeAffinePolynomialEquiv_constant R a
    cases A
    simp only [CubicCoefficients.map,LinearCoefficients.map,RingHom.comp_apply,dehomogenizeAux_C,hn]
  rw [hEq]
  simp only [dehomogenizeAux_C,dehomogenizeAux_X_self,
    dehomogenizeAux_X_ne (Polynomial R) 0 (by decide : (1 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne (Polynomial R) 0 (by decide : (2 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne (Polynomial R) 0 (by decide : (3 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne (Polynomial R) 0 (by decide : (4 : Fin 5) ≠ 0),map_one]
  congr 1
  all_goals first
    | exact (relativeAffinePolynomialEquiv_base R).symm
    | exact (relativeAffinePolynomialEquiv_fibre R _ (by decide)).symm

#print axioms relativeAffinePolynomialEquiv_natural
#print axioms relativeFiniteCubicEquation_formula

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
