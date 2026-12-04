import Mumford.CubicNewtonBoundaryNumeratorLinear
import Mumford.CubicNativeNewtonCommonRestriction

/-! On intersections of the actual Newton charts, the zero-pole
coefficient restrictions agree exactly when the corresponding native
boundary logarithmic fractions agree in the common torus. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev E (a : Fin 29) := chartBoundaryIndices a
private abbrev t (a : Fin 29) := etalePolynomialBoundaryProduct (K := ℂ) (A := P) (E a)
private abbrev aToTorus (a : Fin 29) := CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).toAlgHom
private abbrev torusToA (a : Fin 29) := CommAlgCat.ofHom (nativeLaurentTorusAlgEquiv a).symm.toAlgHom

private theorem chartToTorus_inverse (a : Fin 29) :
    aToTorus a ≫ torusToA a = 𝟙 (CommAlgCat.of ℂ LaurentRing) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact (nativeLaurentTorusAlgEquiv a).symm_apply_apply x

/-- A degree-four affine boundary logarithmic numerator divided by
the actual boundary equation, expressed in the common torus. -/
def commonBoundaryFourFraction (a : Fin 29) (w : logNumeratorLattice (K := ℂ) 4 (t a)) :
    ⋀[LaurentRing]^4 Ω[LaurentRing⁄ℂ] :=
  formsMap (torusToA a) 4 (normalizedBoundaryNumerator a (E a) 4 w.val)

/-- The same rational-form comparison in degree five. -/
def commonBoundaryTopFraction (a : Fin 29) (w : logNumeratorLattice (K := ℂ) 5 (t a)) :
    ⋀[LaurentRing]^5 Ω[LaurentRing⁄ℂ] :=
  formsMap (torusToA a) 5 (normalizedBoundaryNumerator a (E a) 5 w.val)

theorem commonBoundaryFourFraction_eq_coefficient (a : Fin 29)
    (x : faceFourCoefficientSections (maximalFace a)) :
    commonBoundaryFourFraction a (fourCoefficientSectionLinearEquivBoundaryNumerator a x) =
      faceFourCoefficientToCommonForm (maximalFace a) x := by
  unfold commonBoundaryFourFraction
  rw [show (fourCoefficientSectionLinearEquivBoundaryNumerator a x).val =
    (fourCoefficientSectionEquivBoundaryNumerator a x).val from rfl,
    normalized_fourCoefficientSectionEquivBoundaryNumerator]
  change formsMap (torusToA a) 4 (originalLaurentFour a (faceFourLaurent (maximalFace a) x)) =
    intrinsicLaurentFour (faceFourLaurent (maximalFace a) x)
  rw [← intrinsicLaurentFour_restrict, ← formsMap_comp, chartToTorus_inverse, formsMap_id]

theorem commonBoundaryTopFraction_eq_coefficient (a : Fin 29)
    (x : faceTopCoefficientSections (maximalFace a)) :
    commonBoundaryTopFraction a (topCoefficientSectionLinearEquivBoundaryNumerator a x) =
      faceTopCoefficientToCommonForm (maximalFace a) x := by
  unfold commonBoundaryTopFraction
  rw [show (topCoefficientSectionLinearEquivBoundaryNumerator a x).val =
    (topCoefficientSectionEquivBoundaryNumerator a x).val from rfl,
    normalized_topCoefficientSectionEquivBoundaryNumerator]
  change formsMap (torusToA a) 5
    (nativeLaurentTorusEquiv a (faceTopLaurent (maximalFace a) x) • originalTorusVolume a) =
      intrinsicLaurentTop (faceTopLaurent (maximalFace a) x)
  rw [← intrinsicLaurentTop_restrict, ← formsMap_comp, chartToTorus_inverse, formsMap_id]

private theorem faceFourCoefficientCommonForm_injective (S : NewtonFace) :
    Function.Injective (faceFourCoefficientToCommonForm S) := by
  intro x y h
  have h' := congrArg (formsMap (aToTorus 0) 4) h
  change formsMap (aToTorus 0) 4 (intrinsicLaurentFour (faceFourLaurent S x)) =
    formsMap (aToTorus 0) 4 (intrinsicLaurentFour (faceFourLaurent S y)) at h'
  rw [intrinsicLaurentFour_restrict, intrinsicLaurentFour_restrict] at h'
  have hL := (originalLaurentFour_bijective 0).injective h'
  funext k
  exact (RayHeight.toricCoefficientSectionExpansion_injective _ S)
    (congrArg AddMonoidAlgebra.coeff (congrFun hL k))

private theorem faceTopCoefficientCommonForm_injective (S : NewtonFace) :
    Function.Injective (faceTopCoefficientToCommonForm S) := by
  intro x y h
  have h' := congrArg (formsMap (aToTorus 0) 5) h
  change formsMap (aToTorus 0) 5 (intrinsicLaurentTop (faceTopLaurent S x)) =
    formsMap (aToTorus 0) 5 (intrinsicLaurentTop (faceTopLaurent S y)) at h'
  rw [intrinsicLaurentTop_restrict, intrinsicLaurentTop_restrict] at h'
  exact (RayHeight.toricCoefficientSectionExpansion_injective _ S)
    (congrArg AddMonoidAlgebra.coeff ((originalLaurentTop_bijective 0).injective h'))

/-- The five degree-four coefficient sections are determined by their
joint Laurent form. -/
theorem faceFourCoefficientToCommonForm_injective (S : NewtonFace) :
    Function.Injective (faceFourCoefficientToCommonForm S) :=
  faceFourCoefficientCommonForm_injective S

/-- A top coefficient section is determined by its Laurent form. -/
theorem faceTopCoefficientToCommonForm_injective (S : NewtonFace) :
    Function.Injective (faceTopCoefficientToCommonForm S) :=
  faceTopCoefficientCommonForm_injective S

/-- The degree-four comparison identifies the gluing equations on
each actual common Newton face. -/
theorem boundaryFourCoefficient_overlap_iff {S : NewtonFace} {a b : Fin 29}
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceFourCoefficientSections (maximalFace a))
    (y : faceFourCoefficientSections (maximalFace b)) :
    faceFourCoefficientRestriction ha x = faceFourCoefficientRestriction hb y ↔
      commonBoundaryFourFraction a (fourCoefficientSectionLinearEquivBoundaryNumerator a x) =
        commonBoundaryFourFraction b (fourCoefficientSectionLinearEquivBoundaryNumerator b y) := by
  rw [commonBoundaryFourFraction_eq_coefficient, commonBoundaryFourFraction_eq_coefficient,
    ← faceFourCoefficientToCommonForm_restrict ha, ← faceFourCoefficientToCommonForm_restrict hb]
  exact (faceFourCoefficientCommonForm_injective S).eq_iff.symm

/-- The degree-five comparison identifies the gluing equations on
each actual common Newton face. -/
theorem boundaryTopCoefficient_overlap_iff {S : NewtonFace} {a b : Fin 29}
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (x : faceTopCoefficientSections (maximalFace a))
    (y : faceTopCoefficientSections (maximalFace b)) :
    (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le ha)).op x =
      (zeroPoleCoefficient 5).presheaf.map (homOfLE (openFace_le hb)).op y ↔
      commonBoundaryTopFraction a (topCoefficientSectionLinearEquivBoundaryNumerator a x) =
        commonBoundaryTopFraction b (topCoefficientSectionLinearEquivBoundaryNumerator b y) := by
  rw [commonBoundaryTopFraction_eq_coefficient, commonBoundaryTopFraction_eq_coefficient,
    ← faceTopCoefficientToCommonForm_restrict ha, ← faceTopCoefficientToCommonForm_restrict hb]
  exact (faceTopCoefficientCommonForm_injective S).eq_iff.symm

#print axioms boundaryFourCoefficient_overlap_iff
#print axioms boundaryTopCoefficient_overlap_iff

end
end Mumford.Cubic.Toric
