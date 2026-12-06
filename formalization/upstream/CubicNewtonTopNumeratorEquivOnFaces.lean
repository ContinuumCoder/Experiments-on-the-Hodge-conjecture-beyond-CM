import MumfordUpstream.CubicNewtonFacePolynomialFractionSpan
import MumfordUpstream.CubicNewtonTopNumeratorsOnFaces

/-! The literal top coefficient module is the entire native
logarithmic numerator module on every affine Newton face. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)
private abbrev L := Forms (CommAlgCat.of ℂ LaurentRing) 5

local instance newtonTopNumeratorEquivComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private def topCoefficientCommonAddHom (S : NewtonFace) : faceTopCoefficientSections S →+ L where
  toFun := faceTopCoefficientToCommonForm S
  map_zero' := by simp [faceTopCoefficientToCommonForm, intrinsicLaurentTop, faceTopLaurent]
  map_add' x y := by
    simp only [faceTopCoefficientToCommonForm, intrinsicLaurentTop, faceTopLaurent, map_add,
      AddMonoidAlgebra.ofCoeff_add, add_smul]

private theorem every_newtonTopFraction_is_coefficient (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) 5 (newtonExceptionalSection S a ha)) :
    ∃ x : faceTopCoefficientSections S,
      newtonExceptionalLogFraction 5 S a ha w = faceTopCoefficientToCommonForm S x := by
  apply newtonFaceLogFraction_mem_of_polynomial 5 S a ha (topCoefficientCommonAddHom S) _ _ w
  · exact faceTopCoefficientToCommonForm_smul S
  · intro p
    let g := (topCoefficientSectionLinearEquivBoundaryNumerator a).symm p
    let y := (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le ha)).op g
    refine ⟨y,?_⟩
    rw [newtonExceptionalLogFraction_of_polynomial]
    change commonBoundaryTopFraction a p = faceTopCoefficientToCommonForm S y
    have hp : (topCoefficientSectionLinearEquivBoundaryNumerator a) g = p :=
      (topCoefficientSectionLinearEquivBoundaryNumerator a).apply_symm_apply p
    rw [← hp, commonBoundaryTopFraction_eq_coefficient]
    exact (faceTopCoefficientToCommonForm_restrict ha g).symm

/-- On every affine Newton face, the top coefficient module and the
native numerator module agree over the actual structure-sheaf ring. -/
def newtonTopNumeratorOnFaceEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceTopCoefficientSections S ≃ₗ[R S]
      logNumeratorLattice (K := ℂ) 5 (newtonExceptionalSection S a ha) := by
  let g := newtonTopNumerator_on_face S a ha
  have h (x : faceTopCoefficientSections S) :
      newtonExceptionalLogFraction 5 S a ha (g x) = faceTopCoefficientToCommonForm S x :=
    newtonTopNumerator_on_face_fraction S a ha x
  have hG : Function.Bijective g := by
    constructor
    · intro x y hxy
      have H := (h x).symm.trans ((congrArg (newtonExceptionalLogFraction 5 S a ha) hxy).trans (h y))
      exact faceTopCoefficientToCommonForm_injective S H
    · intro w
      obtain ⟨x,hx⟩ := every_newtonTopFraction_is_coefficient S a ha w
      exact ⟨x, newtonExceptionalLogFraction_injective 5 S a ha ((h x).trans hx.symm)⟩
  exact LinearEquiv.ofBijective {
    toFun := g
    map_add' := fun x y => newtonExceptionalLogFraction_injective 5 S a ha (by
      rw [newtonExceptionalLogFraction_add, h, h, h]
      exact map_add (topCoefficientCommonAddHom S) x y)
    map_smul' := fun r x => newtonExceptionalLogFraction_injective 5 S a ha (by
      rw [newtonExceptionalLogFraction_smul]
      change newtonExceptionalLogFraction 5 S a ha (g (r • x)) =
        faceScalarToCommonTorus S r • newtonExceptionalLogFraction 5 S a ha (g x)
      rw [h,h,faceTopCoefficientToCommonForm_smul])
    } hG

#print axioms newtonTopNumeratorOnFaceEquiv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
