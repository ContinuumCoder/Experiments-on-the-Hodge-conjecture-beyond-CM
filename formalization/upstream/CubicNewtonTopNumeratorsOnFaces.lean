import MumfordUpstream.CubicNewtonCartierCoefficientGluing
import MumfordUpstream.CubicNewtonCoefficientFaceGenerators

/-! Top coefficient sections on all affine Newton faces determine
native logarithmic numerators, with compatible actual restrictions. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance newtonTopFaceComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- A top coefficient section on any affine Newton face has exactly
one numerator whose actual fraction is that coefficient's Laurent form. -/
theorem existsUnique_newtonTopNumerator_on_face (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceTopCoefficientSections S) :
    ∃! w : logNumeratorLattice (K := ℂ) 5 (newtonExceptionalSection S a ha),
      newtonExceptionalLogFraction 5 S a ha w = faceTopCoefficientToCommonForm S x := by
  let T := maximalFace a
  let g := coefficientFaceGenerator (zeroPoleHeight 5) T a le_rfl
  obtain ⟨r,hr⟩ := exists_coefficientFace_smul_chartGenerator (zeroPoleHeight 5) S a ha x
  let p := topCoefficientSectionLinearEquivBoundaryNumerator a g
  let w := newtonLogNumeratorOfPolynomial 5 a p
  let v := newtonExceptionalLogNumeratorRestriction 5 ha a le_rfl w
  have hW : newtonExceptionalLogFraction 5 T a le_rfl w = faceTopCoefficientToCommonForm T g := by
    change newtonExceptionalLogFraction 5 (maximalFace a) a le_rfl (newtonLogNumeratorOfPolynomial 5 a p) = _
    rw [newtonExceptionalLogFraction_of_polynomial]
    exact commonBoundaryTopFraction_eq_coefficient a g
  have hV : newtonExceptionalLogFraction 5 S a ha (r • v) = faceTopCoefficientToCommonForm S x := by
    have hv : newtonExceptionalLogFraction 5 S a ha v = newtonExceptionalLogFraction 5 T a le_rfl w :=
      newtonExceptionalLogFraction_restrict 5 ha a le_rfl w
    rw [newtonExceptionalLogFraction_smul, hv, hW,
      ← faceTopCoefficientToCommonForm_restrict ha g]
    change faceScalarToCommonTorus S r • faceTopCoefficientToCommonForm S
      ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le ha)).op g) = _
    rw [← faceTopCoefficientToCommonForm_smul]
    exact congrArg (faceTopCoefficientToCommonForm S) hr
  refine ⟨r • v, hV, fun z hz => newtonExceptionalLogFraction_injective 5 S a ha (hz.trans hV.symm)⟩

/-- The actual logarithmic volume-form numerator attached to a
Newton top coefficient on an affine face. -/
def newtonTopNumerator_on_face (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceTopCoefficientSections S) :
    logNumeratorLattice (K := ℂ) 5 (newtonExceptionalSection S a ha) :=
  (existsUnique_newtonTopNumerator_on_face S a ha x).choose

theorem newtonTopNumerator_on_face_fraction (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (x : faceTopCoefficientSections S) :
    newtonExceptionalLogFraction 5 S a ha (newtonTopNumerator_on_face S a ha x) =
      faceTopCoefficientToCommonForm S x :=
  (existsUnique_newtonTopNumerator_on_face S a ha x).choose_spec.1

/-- The actual top coefficient-to-Cartier section comparison is
natural on every face of every Čech intersection. -/
theorem newtonTopCoefficientCartierSection_restrict {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceTopCoefficientSections T) :
    (newtonExceptionalLogForms 5).val.map (homOfLE (openFace_le h)).op
      (newtonExceptionalLogSection 5 T a ha (newtonTopNumerator_on_face T a ha x)) =
    newtonExceptionalLogSection 5 S b hb (newtonTopNumerator_on_face S b hb
      ((zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le h)).op x)) := by
  apply newtonExceptionalLogSection_restrict_of_fraction_eq 5 h a b ha hb
  rw [newtonTopNumerator_on_face_fraction, newtonTopNumerator_on_face_fraction,
    faceTopCoefficientToCommonForm_restrict h x]

#print axioms existsUnique_newtonTopNumerator_on_face
#print axioms newtonTopCoefficientCartierSection_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
