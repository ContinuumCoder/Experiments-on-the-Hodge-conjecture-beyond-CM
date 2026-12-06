import MumfordUpstream.CubicNewtonFacePolynomialEtale
import MumfordUpstream.CubicNewtonCartierFractionRestriction

/-! Native log numerators on the literal affine Newton face are the
étale scalar extension of the polynomial-chart numerators. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev Z := Over.mk witnessNewtonToComplex
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonFaceNumeratorBaseChangeComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private theorem newtonFaceLogNumerator_isBaseChange (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (q : ℕ) :
    let v := newtonFacePolynomialAlgHom S a ha
    letI : Algebra P (R S) := v.toRingHom.toAlgebra
    letI : IsScalarTower ℂ P (R S) := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
    IsBaseChange (R S) (logNumeratorRestriction (K := ℂ) (B := R S) q (chartExceptionalEquation a)) := by
  let v := newtonFacePolynomialAlgHom S a ha
  let : Algebra P (R S) := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ P (R S) := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
  let : Algebra.Etale P (R S) :=
    ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom v.toRingHom)).mp
      (newtonFacePolynomialAlgHom_etale S a ha)).toAlgebra
  exact logNumeratorRestriction_isBaseChange (K := ℂ) (B := R S) q (chartExceptionalEquation a)

/-- Étale extension of the polynomial numerator to the actual
exceptional equation on the smaller affine Newton face. -/
def newtonFacePolynomialNumeratorEquiv (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (q : ℕ) :
    letI : Algebra P (R S) := (newtonFacePolynomialAlgHom S a ha).toRingHom.toAlgebra
    (R S) ⊗[P] logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a) ≃ₗ[R S]
      logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha) := by
  let v := newtonFacePolynomialAlgHom S a ha
  let : Algebra P (R S) := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ P (R S) := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
  let h := newtonFaceLogNumerator_isBaseChange S a ha q
  have he : algebraMap P (R S) (chartExceptionalEquation a) = newtonExceptionalSection S a ha :=
    newtonFacePolynomialAlgHom_exceptional S a ha
  exact h.equiv.trans (LinearEquiv.ofEq _ _ (congrArg (logNumeratorLattice (K := ℂ) q) he))

/-- The geometrically restricted numerator is the pure tensor in
the étale extension of the original polynomial numerator module. -/
theorem newtonFacePolynomialNumeratorEquiv_tmul (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (q : ℕ) (r : R S)
    (w : logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a)) :
    letI : Algebra P (R S) := (newtonFacePolynomialAlgHom S a ha).toRingHom.toAlgebra
    newtonFacePolynomialNumeratorEquiv S a ha q (r ⊗ₜ[P] w) =
      r • newtonExceptionalLogNumeratorRestriction q ha a le_rfl (newtonLogNumeratorOfPolynomial q a w) := by
  let v := newtonFacePolynomialAlgHom S a ha
  let : Algebra P (R S) := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ P (R S) := IsScalarTower.of_algebraMap_eq (fun z => (v.commutes z).symm)
  let f := (homOfLE (openFace_le ha)).op
  let : Algebra (R (maximalFace a)) (R S) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R (maximalFace a)) (R S) :=
    IsScalarTower.of_algebraMap_eq (fun z => ((sectionRestriction Z f).commutes z).symm)
  let t := newtonLogNumeratorOfPolynomial q a w
  apply Subtype.ext
  change (newtonFacePolynomialNumeratorEquiv S a ha q (r ⊗ₜ[P] w)).val =
    r • coefficientExteriorMap ℂ (R (maximalFace a)) (R S) q t.val
  have hL : (newtonFacePolynomialNumeratorEquiv S a ha q (r ⊗ₜ[P] w)).val =
      r • coefficientExteriorMap ℂ P (R S) q w.val := by
    unfold newtonFacePolynomialNumeratorEquiv
    rw [LinearEquiv.trans_apply, (newtonFaceLogNumerator_isBaseChange S a ha q).equiv_tmul]
    rfl
  rw [hL]
  apply congrArg (r • ·)
  have hP : coefficientExteriorMap ℂ P (R S) q w.val = formsMap (CommAlgCat.ofHom v) q w.val :=
    LinearMap.congr_fun (coefficientExteriorMap_restrict P (R S) q) w.val
  have hT : coefficientExteriorMap ℂ (R (maximalFace a)) (R S) q t.val =
      formsMap (CommAlgCat.ofHom (sectionRestriction Z f)) q t.val :=
    (sectionCoefficientExterior_eq Z f q t.val).symm
  rw [hP,hT]
  change formsMap (CommAlgCat.ofHom v) q w.val = formsMap (CommAlgCat.ofHom (sectionRestriction Z f)) q
    (formsMap (CommAlgCat.ofHom (newtonPolynomialSectionRingAlgEquiv a).symm.toAlgHom) q w.val)
  rw [← formsMap_comp]
  rfl

#print axioms newtonFacePolynomialNumeratorEquiv
#print axioms newtonFacePolynomialNumeratorEquiv_tmul

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
