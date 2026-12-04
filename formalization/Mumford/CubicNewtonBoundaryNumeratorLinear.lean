import Mumford.CubicNewtonBoundaryNumerator
import Mumford.CubicNativeNewtonCommonScalar
import Mumford.CubicWitnessNewtonStrictScheme

/-! The intrinsic log numerator comparison respects polynomial-chart scalars. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry KaehlerDifferential

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

private abbrev P := MvPolynomial (Fin 5) ℂ

/-- Coordinate ring of the actual affine open, expressed in its Newton variables. -/
def newtonPolynomialSectionRingEquiv (a : Fin 29) :
    Γ(witnessNewtonScheme, openFace (maximalFace a)) ≃+* P :=
  (faceSectionRingIso (maximalFace a)).commRingCatIsoToRingEquiv.trans
    (actualNewtonChartPolynomialEquiv a)

private theorem newtonPolynomialSectionRingEquiv_torus (a : Fin 29) (r : P) :
    nativeLaurentTorusEquiv a (faceScalarToCommonTorus (maximalFace a)
      ((newtonPolynomialSectionRingEquiv a).symm r)) =
        algebraMap P (NewtonChartTorus a) r := by
  let t := (faceSectionRingIso (maximalFace a)).commRingCatIsoToRingEquiv
    ((newtonPolynomialSectionRingEquiv a).symm r)
  let E := AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalFaceCharacterEquiv a)
  have ht : AddMonoidAlgebra.mapDomain (fun u : faceMonoid a Finset.univ => u.val) (E t) =
      rayRingToLaurent (maximalFace a) t := by
    let inc : faceMonoid a Finset.univ →+ LatticeCharacter :=
      { toFun u := u.val, map_zero' := rfl, map_add' _ _ := rfl }
    change ((AddMonoidAlgebra.mapDomainRingHom ℂ inc).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ (maximalFaceCharacterEquiv a).toAddMonoidHom)) t = _
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have hp : chartPolynomialEquiv a (E t) = r :=
    (newtonPolynomialSectionRingEquiv a).apply_symm_apply r
  change nativeLaurentTorusEquiv a (rayRingToLaurent (maximalFace a) t) = _
  simpa only [ht,hp] using nativeLaurentTorusEquiv_chartInclusion a (E t)

/-- The polynomial variables of a maximal chart act via the inverse coordinate isomorphism. -/
abbrev newtonPolynomialCoefficientModule (a : Fin 29) (k : Fin 6) :
    Module P Γ(zeroPoleCoefficient k, openFace (maximalFace a)) :=
  Module.compHom _ (newtonPolynomialSectionRingEquiv a).symm.toRingHom

attribute [local instance] newtonPolynomialCoefficientModule

private theorem fourCoefficientSectionEquivLog_smul (a : Fin 29) (r : P)
    (x : faceFourCoefficientSections (maximalFace a)) :
    fourCoefficientSectionEquivLog a (r • x) = r • fourCoefficientSectionEquivLog a x := by
  apply Subtype.ext
  let s := (newtonPolynomialSectionRingEquiv a).symm r
  change originalLaurentFour a (faceFourLaurent (maximalFace a) (fun k => s • x k)) =
    (algebraMap P (NewtonChartTorus a) r) • originalLaurentFour a (faceFourLaurent (maximalFace a) x)
  simp only [originalLaurentFour, faceFourLaurent_smul, map_mul, Finset.smul_sum, mul_smul,
    s, newtonPolynomialSectionRingEquiv_torus]

private theorem topCoefficientSectionEquivLog_smul (a : Fin 29) (r : P)
    (x : faceTopCoefficientSections (maximalFace a)) :
    topCoefficientSectionEquivLog a (r • x) = r • topCoefficientSectionEquivLog a x := by
  apply Subtype.ext
  let s := (newtonPolynomialSectionRingEquiv a).symm r
  change nativeLaurentTorusEquiv a (faceTopLaurent (maximalFace a) (s • x)) • originalTorusVolume a =
    (algebraMap P (NewtonChartTorus a) r) •
      (nativeLaurentTorusEquiv a (faceTopLaurent (maximalFace a) x) • originalTorusVolume a)
  rw [faceTopLaurent_smul, map_mul, mul_smul, newtonPolynomialSectionRingEquiv_torus]

/-- The actual zero-pole degree-four coefficient module is the local
logarithmic numerator module over the polynomial-chart ring. -/
def fourCoefficientSectionLinearEquivBoundaryNumerator (a : Fin 29) :
    faceFourCoefficientSections (maximalFace a) ≃ₗ[P]
      logNumeratorLattice (K := ℂ) 4
        (etalePolynomialBoundaryProduct (K := ℂ) (A := P) (chartBoundaryIndices a)) where
  __ := fourCoefficientSectionEquivBoundaryNumerator a
  map_smul' r x := by
    change fourCoefficientSectionEquivBoundaryNumerator a (r • x) =
      r • fourCoefficientSectionEquivBoundaryNumerator a x
    apply Subtype.ext
    apply normalizedBoundaryNumerator_injective a (chartBoundaryIndices a) 4
    rw [Submodule.coe_smul, map_smul (normalizedBoundaryNumerator a (chartBoundaryIndices a) 4),
      normalized_fourCoefficientSectionEquivBoundaryNumerator,
      normalized_fourCoefficientSectionEquivBoundaryNumerator, fourCoefficientSectionEquivLog_smul]
    rfl

/-- The analogous chart-linear statement for the degree-five coefficient. -/
def topCoefficientSectionLinearEquivBoundaryNumerator (a : Fin 29) :
    faceTopCoefficientSections (maximalFace a) ≃ₗ[P]
      logNumeratorLattice (K := ℂ) 5
        (etalePolynomialBoundaryProduct (K := ℂ) (A := P) (chartBoundaryIndices a)) where
  __ := topCoefficientSectionEquivBoundaryNumerator a
  map_smul' r x := by
    change topCoefficientSectionEquivBoundaryNumerator a (r • x) =
      r • topCoefficientSectionEquivBoundaryNumerator a x
    apply Subtype.ext
    apply normalizedBoundaryNumerator_injective a (chartBoundaryIndices a) 5
    rw [Submodule.coe_smul, map_smul (normalizedBoundaryNumerator a (chartBoundaryIndices a) 5),
      normalized_topCoefficientSectionEquivBoundaryNumerator,
      normalized_topCoefficientSectionEquivBoundaryNumerator, topCoefficientSectionEquivLog_smul]
    rfl

#print axioms fourCoefficientSectionLinearEquivBoundaryNumerator
#print axioms topCoefficientSectionLinearEquivBoundaryNumerator

end
end Mumford.Cubic.Toric
