import MumfordUpstream.CubicNewtonTopNumeratorEquivOnFaces
import MumfordUpstream.CubicNewtonFourNumeratorEquivOnFaces
import MumfordUpstream.CartierLogSectionLinearity

/-! The coefficient realizations on the Newton cover and its affine
intersections are linear over their actual affine coordinate rings. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonCartierCoefficientMapsComplex (S : NewtonFace) :
    Algebra ℂ (R S) := specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

def newtonTopCoefficientCartierLinear (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceTopCoefficientSections S →ₗ[R S] (newtonExceptionalLogForms 5).val.obj (op (openFace S)) :=
  (newtonExceptionalLogSectionLinear 5 S a ha).comp (newtonTopNumeratorOnFaceEquiv S a ha).toLinearMap

def newtonFourCoefficientCartierLinear (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceFourCoefficientSections S →ₗ[R S] (newtonExceptionalLogForms 4).val.obj (op (openFace S)) :=
  (newtonExceptionalLogSectionLinear 4 S a ha).comp (newtonFourNumeratorOnFaceEquiv S a ha).toLinearMap

theorem newtonTopCoefficientCartierLinear_apply (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceTopCoefficientSections S) :
    newtonTopCoefficientCartierLinear S a ha x =
      newtonExceptionalLogSection 5 S a ha (newtonTopNumerator_on_face S a ha x) := rfl

theorem newtonFourCoefficientCartierLinear_apply (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceFourCoefficientSections S) :
    newtonFourCoefficientCartierLinear S a ha x =
      newtonExceptionalLogSection 4 S a ha (newtonFourNumerator_on_face S a ha x) := rfl

theorem newtonTopCoefficientCartierLinear_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceTopCoefficientSections T) :
    (newtonExceptionalLogForms 5).val.map (homOfLE (openFace_le h)).op
      (newtonTopCoefficientCartierLinear T a ha x) =
    newtonTopCoefficientCartierLinear S b hb
      ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op x) :=
  newtonTopCoefficientCartierSection_restrict h a b ha hb x

theorem newtonFourCoefficientCartierLinear_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceFourCoefficientSections T) :
    (newtonExceptionalLogForms 4).val.map (homOfLE (openFace_le h)).op
      (newtonFourCoefficientCartierLinear T a ha x) =
    newtonFourCoefficientCartierLinear S b hb (faceFourCoefficientRestriction h x) :=
  newtonFourCoefficientCartierSection_restrict h a b ha hb x

#print axioms newtonTopCoefficientCartierLinear_restrict
#print axioms newtonFourCoefficientCartierLinear_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
