import MumfordUpstream.CubicRelativeProjectiveForms
import MumfordUpstream.CubicCompactPivotJacobian

/-! Ordinary polynomial coordinates on every compact chart over the parameter algebra. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open MvPolynomial Mumford.CubicDivisorTransition
open CubicAlgebraicDivisorCharts CubicAlgebraicEquations CubicCompactPivotChart
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {R S : Type} [CommRing R] [CommRing S]

abbrev RelativePivotRing (R : Type) [CommRing R] (p : Fin 5) := MvPolynomial {j : Fin 5 // j ≠ p} (Polynomial R)

abbrev relativePivotFlatten (R : Type) [CommRing R] (p : Fin 5) : MvPolynomial (PivotIndex p) R ≃ₐ[R] RelativePivotRing R p :=
  optionEquivRight R _

def relativePivotEquation (A : CubicCoefficients R) (b : Bool) (p : Fin 5) : RelativePivotRing R p :=
  dehomogenizeAux (Polynomial R) p (relativeChartCubicForm A b)

def relativePivotPolynomial (A : CubicCoefficients R) (b : Bool) (p : Fin 5) : MvPolynomial (PivotIndex p) R :=
  (relativePivotFlatten R p).symm (relativePivotEquation A b p)

theorem relativePivotFlatten_natural (f : R →+* S) (p : Fin 5) :
    (MvPolynomial.map (Polynomial.mapRingHom f)).comp (relativePivotFlatten R p).toRingHom =
      (relativePivotFlatten S p).toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.map (Polynomial.mapRingHom f) (optionEquivRight R _ (C r)) =
      optionEquivRight S _ (MvPolynomial.map f (C r))
    rw [optionEquivRight_C,MvPolynomial.map_C,MvPolynomial.map_C,optionEquivRight_C]
    exact congrArg C (Polynomial.map_C (f := f))
  · rintro (_ | i)
    · change MvPolynomial.map (Polynomial.mapRingHom f) (optionEquivRight R _ (X none)) =
        optionEquivRight S _ (MvPolynomial.map f (X none))
      rw [optionEquivRight_X_none,MvPolynomial.map_C,MvPolynomial.map_X,optionEquivRight_X_none]
      exact congrArg C (Polynomial.map_X (f := f))
    · change MvPolynomial.map (Polynomial.mapRingHom f) (optionEquivRight R _ (X (some i))) =
        optionEquivRight S _ (MvPolynomial.map f (X (some i)))
      rw [optionEquivRight_X_some,MvPolynomial.map_X,MvPolynomial.map_X,optionEquivRight_X_some]

private theorem dehomogenizeAux_map {B T : Type} [CommRing B] [CommRing T]
    (f : B →+* T) (p : Fin 5) :
    (MvPolynomial.map f).comp (dehomogenizeAux B p) = (dehomogenizeAux T p).comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,dehomogenizeAux_C,MvPolynomial.map_C]
  · intro i
    simp only [RingHom.comp_apply,MvPolynomial.map_X]
    by_cases hi : i = p
    · subst i
      rw [dehomogenizeAux_X_self,dehomogenizeAux_X_self,map_one]
    · rw [dehomogenizeAux_X_ne B p hi,dehomogenizeAux_X_ne T p hi,MvPolynomial.map_X]

/-- Specializing a flattened projective chart gives the original complex
affine equation with the same base and projective coordinates. -/
theorem relativePivotPolynomial_specializes (f : R →+* S) (A : CubicCoefficients R) (b : Bool) (p : Fin 5) :
    MvPolynomial.map f (relativePivotPolynomial A b p) = relativePivotPolynomial (A.map f) b p := by
  apply (relativePivotFlatten S p).injective
  have h := RingHom.congr_fun (relativePivotFlatten_natural f p) (relativePivotPolynomial A b p)
  change MvPolynomial.map (Polynomial.mapRingHom f) ((relativePivotFlatten R p) (relativePivotPolynomial A b p)) =
    relativePivotFlatten S p (MvPolynomial.map f (relativePivotPolynomial A b p)) at h
  rw [← h]
  have hR : relativePivotFlatten R p (relativePivotPolynomial A b p) = relativePivotEquation A b p :=
    (relativePivotFlatten R p).apply_symm_apply _
  have hS : relativePivotFlatten S p (relativePivotPolynomial (A.map f) b p) = relativePivotEquation (A.map f) b p :=
    (relativePivotFlatten S p).apply_symm_apply _
  rw [hR,hS]
  have h₀ := RingHom.congr_fun (dehomogenizeAux_map (Polynomial.mapRingHom f) p)
    (relativeChartCubicForm A b : MvPolynomial (Fin 5) (Polynomial R))
  exact h₀.trans (congrArg (dehomogenizeAux (Polynomial S) p) (relativeChartCubic_specializes f A b))

theorem relativePivotPolynomial_complex (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    relativePivotPolynomial A b p = pivotPolynomial A b p := by
  cases b <;> rfl

#print axioms relativePivotPolynomial_specializes
#print axioms relativePivotPolynomial_complex

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
