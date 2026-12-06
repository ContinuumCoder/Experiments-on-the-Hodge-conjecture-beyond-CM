import Mumford.CubicToricCoefficientLineBundle

/-! The coefficient frame of a maximal chart remains a generator on
every smaller affine face, including actual Čech intersections. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)
private abbrev N (k : RayHeight.RayHeight) := RayHeight.witnessToricCoefficientModule k

private def coefficientFaceGeneratorValue (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) : R S :=
  (faceSectionRingIso S).inv (RayHeight.thresholdMonomial S a ha k)

private theorem coefficientFaceGeneratorValue_mem (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    coefficientFaceGeneratorValue k S a ha ∈
      RingHom.ker ((RayHeight.witnessCoefficientImmersion k).app (openFace S)).hom := by
  rw [RayHeight.coefficientFaceRing_kernel, RayHeight.toricCoefficientIdeal_eq S a ha k]
  change (faceSectionRingIso S).commRingCatIsoToRingEquiv
    ((faceSectionRingIso S).commRingCatIsoToRingEquiv.symm (RayHeight.thresholdMonomial S a ha k)) ∈ _
  rw [RingEquiv.apply_symm_apply]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The coefficient generator on the literal affine face, in the
coordinates supplied by a chosen maximal chart. -/
def coefficientFaceGenerator (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) : Γ(N k, openFace S) :=
  (schemeIdealModuleSectionsIso (RayHeight.witnessCoefficientImmersion k) (openFace S)).inv
    ⟨coefficientFaceGeneratorValue k S a ha, coefficientFaceGeneratorValue_mem k S a ha⟩

private theorem coefficientFaceGenerator_sectionLinear (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion k) (openFace S)
      (coefficientFaceGenerator k S a ha) = coefficientFaceGeneratorValue k S a ha := by
  rw [schemeIdealModuleSectionLinear_apply]
  exact schemeIdealModuleSectionsIso_inv_apply (RayHeight.witnessCoefficientImmersion k) (openFace S) _

private theorem coefficientFaceGenerator_expansion (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    RayHeight.toricCoefficientSectionExpansion k S (coefficientFaceGenerator k S a ha) =
      (AddMonoidAlgebra.single (RayHeight.thresholdCharacter a k) (1 : ℂ) : LaurentRing).coeff := by
  change (rayRingToLaurent S ((faceSectionRingIso S).hom
    (schemeIdealModuleSectionLinear _ _ (coefficientFaceGenerator k S a ha)))).coeff = _
  rw [coefficientFaceGenerator_sectionLinear]
  change (rayRingToLaurent S ((faceSectionRingIso S).commRingCatIsoToRingEquiv
    ((faceSectionRingIso S).commRingCatIsoToRingEquiv.symm (RayHeight.thresholdMonomial S a ha k)))).coeff = _
  rw [RingEquiv.apply_symm_apply]
  simp [rayRingToLaurent, RayHeight.thresholdMonomial, canonicalCharacterInclusion, RayHeight.thresholdExponent]

theorem coefficientFaceGenerator_restrict (k : RayHeight.RayHeight) {S T : NewtonFace}
    (h : S ≤ T) (a : Fin 29) (ha : T ≤ maximalFace a) :
    (N k).presheaf.map (homOfLE (openFace_le h)).op (coefficientFaceGenerator k T a ha) =
      coefficientFaceGenerator k S a (h.trans ha) := by
  apply (RayHeight.toricCoefficientSectionExpansion_injective k S)
  rw [RayHeight.toricCoefficientSectionExpansion_restrict k h,
    coefficientFaceGenerator_expansion, coefficientFaceGenerator_expansion]

/-- Every section on the face is a multiple of the restriction of
the corresponding generator from the maximal affine chart. -/
theorem exists_coefficientFace_smul_chartGenerator (k : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (x : Γ(N k, openFace S)) :
    ∃ r : R S, r • ((N k).presheaf.map (homOfLE (openFace_le ha)).op
      (coefficientFaceGenerator k (maximalFace a) a le_rfl)) = x := by
  let f := schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion k) (openFace S)
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  have hx := schemeIdealModuleSectionLinear_mem (RayHeight.witnessCoefficientImmersion k) (openFace S) x
  rw [RayHeight.coefficientFaceRing_kernel, RayHeight.toricCoefficientIdeal_eq S a ha k] at hx
  have hx' : e (f x) ∈ Ideal.span {RayHeight.thresholdMonomial S a ha k} := hx
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hx'
  refine ⟨e.symm r, schemeIdealModuleSectionLinear_injective _ _ ?_⟩
  change f (e.symm r • ((N k).presheaf.map (homOfLE (openFace_le ha)).op
    (coefficientFaceGenerator k (maximalFace a) a le_rfl))) = f x
  rw [coefficientFaceGenerator_restrict k ha a le_rfl, map_smul, coefficientFaceGenerator_sectionLinear]
  apply e.injective
  change e (e.symm r * e.symm (RayHeight.thresholdMonomial S a ha k)) = _
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  exact hr

#print axioms coefficientFaceGenerator_restrict
#print axioms exists_coefficientFace_smul_chartGenerator

end
end Mumford.Cubic.Toric
