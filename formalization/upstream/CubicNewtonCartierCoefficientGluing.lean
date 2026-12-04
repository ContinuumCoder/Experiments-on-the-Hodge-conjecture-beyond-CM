import MumfordUpstream.CubicNewtonCartierFractionRestriction
import MumfordUpstream.CubicNewtonMaximalLogNumerator
import MumfordUpstream.CubicNewtonBoundaryCoefficientOverlap

/-! The zero-pole coefficient Čech sections determine the same
sections of the actual Cartier log sheaf after clearing denominators. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev L (a : Fin 29) := NewtonChartTorus a
private abbrev E (a : Fin 29) := nativeLaurentTorusAlgEquiv a
private abbrev j (a : Fin 29) := IsScalarTower.toAlgHom ℂ P (L a)
private abbrev f (a : Fin 29) := newtonFaceSectionToLaurent (maximalFace a)

local instance newtonCoefficientGluingComplex (a : Fin 29) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace (maximalFace a)) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace (maximalFace a))

private theorem newtonSectionPolynomial_torus_apply (a : Fin 29) (x : P) :
    f a ((newtonPolynomialSectionRingAlgEquiv a).symm x) =
      (E a).symm (j a x) := by
  apply (E a).injective
  rw [(E a).apply_symm_apply]
  exact newtonPolynomialSectionRingAlgEquiv_torus a x

/-- Clearing the literal exceptional equation in the actual maximal
open gives exactly the original polynomial-chart Laurent form. -/
theorem newtonExceptionalLogFraction_of_polynomial (q : ℕ) (a : Fin 29)
    (w : logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a)) :
    newtonExceptionalLogFraction q (maximalFace a) a le_rfl (newtonLogNumeratorOfPolynomial q a w) =
      formsMap (CommAlgCat.ofHom (E a).symm.toAlgHom) q
        (normalizedBoundaryNumerator a (chartBoundaryIndices a) q w.val) := by
  let d := boundaryTorusUnit a (chartBoundaryIndices a)
  let u := Units.map (E a).symm.toMonoidHom d
  have hu : u.val = f a (newtonExceptionalSection (maximalFace a) a le_rfl) := by
    apply (E a).injective
    change (E a) ((E a).symm d.val) = _
    rw [(E a).apply_symm_apply, boundaryTorusUnit_val]
    have h := newtonPolynomialSectionRingAlgEquiv_torus a (chartExceptionalEquation a)
    rw [newtonPolynomialSectionRingAlgEquiv_symm_exceptional] at h
    exact h.symm
  have hComp : CommAlgCat.ofHom (newtonPolynomialSectionRingAlgEquiv a).symm.toAlgHom ≫
      CommAlgCat.ofHom (f a) =
      CommAlgCat.ofHom (j a) ≫ CommAlgCat.ofHom (E a).symm.toAlgHom :=
    CommAlgCat.hom_ext (AlgHom.ext (newtonSectionPolynomial_torus_apply a))
  rw [newtonExceptionalLogFraction_formula _ _ _ _ _ u hu, newtonLogNumeratorOfPolynomial_val]
  change (u⁻¹).val • formsMap (CommAlgCat.ofHom (f a)) q
      (formsMap (CommAlgCat.ofHom (newtonPolynomialSectionRingAlgEquiv a).symm.toAlgHom) q w.val) =
    formsMap (CommAlgCat.ofHom (E a).symm.toAlgHom) q
      ((d⁻¹).val • coefficientExteriorMap ℂ P (L a) q w.val)
  rw [← formsMap_comp, hComp, formsMap_comp, formsMap_smul]
  have hc : coefficientExteriorMap ℂ P (L a) q w.val = formsMap (CommAlgCat.ofHom (j a)) q w.val :=
    LinearMap.congr_fun (coefficientExteriorMap_restrict P (L a) q) w.val
  rw [hc]
  have hu' : (u⁻¹).val = (E a).symm ((d⁻¹).val) := by
    change ((Units.map (E a).symm.toMonoidHom d)⁻¹).val = _
    rw [← map_inv]
    rfl
  rw [hu'] <;> rfl

private abbrev W (q : ℕ) := newtonExceptionalLogForms q
private abbrev U (a : Fin 29) := openFace (maximalFace a)
private abbrev S (a b : Fin 29) := faceInter (maximalFace a) (maximalFace b)
private abbrev hleft (a b : Fin 29) : S a b ≤ maximalFace a := Finset.inter_subset_left
private abbrev hright (a b : Fin 29) : S a b ≤ maximalFace b := Finset.inter_subset_right

/-- The degree-four zero-pole coefficient sections with the actual
Čech compatibility glue to the native Cartier logarithmic form. -/
theorem existsUnique_newtonLogFour_of_coefficientSections
    (x : ∀ a : Fin 29, faceFourCoefficientSections (maximalFace a))
    (hx : ∀ a b : Fin 29, faceFourCoefficientRestriction (hleft a b) (x a) =
      faceFourCoefficientRestriction (hright a b) (x b)) :
    ∃! s : (W 4).val.obj (op ⊤), ∀ a : Fin 29,
      (W 4).val.map (homOfLE (le_top : U a ≤ ⊤)).op s =
        newtonExceptionalLogSection 4 (maximalFace a) a le_rfl
          (newtonLogNumeratorOfPolynomial 4 a (fourCoefficientSectionLinearEquivBoundaryNumerator a (x a))) := by
  apply existsUnique_newtonCartierLogSection_of_fraction_eq 4
  intro a b
  rw [newtonExceptionalLogFraction_of_polynomial, newtonExceptionalLogFraction_of_polynomial]
  exact (boundaryFourCoefficient_overlap_iff (hleft a b) (hright a b) (x a) (x b)).mp (hx a b)

/-- The top zero-pole coefficient sections with the actual Čech
compatibility glue to the native Cartier logarithmic volume form. -/
theorem existsUnique_newtonLogTop_of_coefficientSections
    (x : ∀ a : Fin 29, faceTopCoefficientSections (maximalFace a))
    (hx : ∀ a b : Fin 29,
      (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le (hleft a b))).op (x a) =
      (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le (hright a b))).op (x b)) :
    ∃! s : (W 5).val.obj (op ⊤), ∀ a : Fin 29,
      (W 5).val.map (homOfLE (le_top : U a ≤ ⊤)).op s =
        newtonExceptionalLogSection 5 (maximalFace a) a le_rfl
          (newtonLogNumeratorOfPolynomial 5 a (topCoefficientSectionLinearEquivBoundaryNumerator a (x a))) := by
  apply existsUnique_newtonCartierLogSection_of_fraction_eq 5
  intro a b
  rw [newtonExceptionalLogFraction_of_polynomial, newtonExceptionalLogFraction_of_polynomial]
  exact (boundaryTopCoefficient_overlap_iff (hleft a b) (hright a b) (x a) (x b)).mp (hx a b)

#print axioms newtonExceptionalLogFraction_of_polynomial
#print axioms existsUnique_newtonLogFour_of_coefficientSections
#print axioms existsUnique_newtonLogTop_of_coefficientSections

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
