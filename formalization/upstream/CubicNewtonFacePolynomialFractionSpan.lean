import MumfordUpstream.CubicNewtonFacePolynomialNumeratorBaseChange

/-! The native log fractions on an affine Newton face are generated
over that face's section ring by the restricted polynomial numerators. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonFaceFractionSpanComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- The normalized Laurent realization, with its additive structure. -/
def newtonExceptionalLogFractionAdd (q : ℕ) (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha) →+
      Forms (CommAlgCat.of ℂ LaurentRing) q where
  toFun := newtonExceptionalLogFraction q S a ha
  map_zero' := by
    have h := newtonExceptionalLogFraction_smul q S a ha 0 0
    simpa only [zero_smul, map_zero] using h
  map_add' := newtonExceptionalLogFraction_add q S a ha

/-- An additive coefficient realization containing the restrictions
of all polynomial numerators and closed under face scalars contains
every native logarithmic fraction on that face. -/
theorem newtonFaceLogFraction_mem_of_polynomial (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) {C : Type} [AddCommGroup C] [Module (R S) C]
    (j : C →+ Forms (CommAlgCat.of ℂ LaurentRing) q)
    (hScalar : ∀ r : R S, ∀ x : C, j (r • x) = newtonFaceSectionToLaurent S r • j x)
    (hj : ∀ p : logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a),
      ∃ x : C, newtonExceptionalLogFraction q (maximalFace a) a le_rfl
        (newtonLogNumeratorOfPolynomial q a p) = j x)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    ∃ x : C, newtonExceptionalLogFraction q S a ha w = j x := by
  let : Algebra P (R S) := (newtonFacePolynomialAlgHom S a ha).toRingHom.toAlgebra
  let e := newtonFacePolynomialNumeratorEquiv S a ha q
  let φ := newtonExceptionalLogFractionAdd q S a ha
  obtain ⟨z, rfl⟩ := e.surjective w
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨0,?_⟩
    change φ (e 0) = j 0
    rw [map_zero, map_zero, map_zero]
  | tmul r p =>
    obtain ⟨x,hx⟩ := hj p
    refine ⟨r • x,?_⟩
    rw [show e (r ⊗ₜ[P] p) = _ from newtonFacePolynomialNumeratorEquiv_tmul S a ha q r p,
      newtonExceptionalLogFraction_smul, newtonExceptionalLogFraction_restrict, hx, hScalar]
  | add z z' hz hz' =>
    obtain ⟨x,hx⟩ := hz
    obtain ⟨y,hy⟩ := hz'
    refine ⟨x+y,?_⟩
    change φ (e (z+z')) = j (x+y)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy

#print axioms newtonFaceLogFraction_mem_of_polynomial

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
