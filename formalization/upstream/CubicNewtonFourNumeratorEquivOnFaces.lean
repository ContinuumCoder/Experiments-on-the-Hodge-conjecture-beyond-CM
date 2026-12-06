import MumfordUpstream.CubicNewtonFacePolynomialFractionSpan
import MumfordUpstream.CubicNewtonFourNumeratorsOnFaces

/-! The entire native degree-four logarithmic numerator module on a
Newton face is the module of its five zero-pole coefficients. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonFourNumeratorEquivComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private theorem every_newtonFourFraction_is_coefficient (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) 4 (newtonExceptionalSection S a ha)) :
    ∃ x : faceFourCoefficientSections S,
      newtonExceptionalLogFraction 4 S a ha w = faceFourCoefficientToCommonForm S x := by
  apply newtonFaceLogFraction_mem_of_polynomial 4 S a ha (fourCoefficientCommonAddHom S) _ _ w
  · exact faceFourCoefficientToCommonForm_smul S
  · intro p
    let g := (fourCoefficientSectionLinearEquivBoundaryNumerator a).symm p
    let y := faceFourCoefficientRestriction ha g
    refine ⟨y,?_⟩
    rw [newtonExceptionalLogFraction_of_polynomial]
    change commonBoundaryFourFraction a p = faceFourCoefficientToCommonForm S y
    have hp : (fourCoefficientSectionLinearEquivBoundaryNumerator a) g = p :=
      (fourCoefficientSectionLinearEquivBoundaryNumerator a).apply_symm_apply p
    rw [← hp, commonBoundaryFourFraction_eq_coefficient]
    exact (faceFourCoefficientToCommonForm_restrict ha g).symm

/-- The degree-four coefficients and the entire native numerator
module agree over the structure-sheaf ring of every Newton face. -/
def newtonFourNumeratorOnFaceEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceFourCoefficientSections S ≃ₗ[R S]
      logNumeratorLattice (K := ℂ) 4 (newtonExceptionalSection S a ha) := by
  let g := newtonFourNumerator_on_face S a ha
  have h (x : faceFourCoefficientSections S) :
      newtonExceptionalLogFraction 4 S a ha (g x) = faceFourCoefficientToCommonForm S x :=
    newtonFourNumerator_on_face_fraction S a ha x
  have hG : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply faceFourCoefficientToCommonForm_injective S
      exact (h x).symm.trans ((congrArg (newtonExceptionalLogFraction 4 S a ha) hxy).trans (h y))
    · intro w
      obtain ⟨x,hx⟩ := every_newtonFourFraction_is_coefficient S a ha w
      exact ⟨x, newtonExceptionalLogFraction_injective 4 S a ha ((h x).trans hx.symm)⟩
  exact LinearEquiv.ofBijective {
    toFun := g
    map_add' := fun x y => newtonExceptionalLogFraction_injective 4 S a ha (by
      rw [newtonExceptionalLogFraction_add, h, h, h]
      exact map_add (fourCoefficientCommonAddHom S) x y)
    map_smul' := fun r x => newtonExceptionalLogFraction_injective 4 S a ha (by
      rw [newtonExceptionalLogFraction_smul]
      change newtonExceptionalLogFraction 4 S a ha (g (r • x)) =
        faceScalarToCommonTorus S r • newtonExceptionalLogFraction 4 S a ha (g x)
      rw [h,h]
      exact faceFourCoefficientToCommonForm_smul S r x)
    } hG

#print axioms newtonFourNumeratorOnFaceEquiv

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
