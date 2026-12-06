import MumfordUpstream.CubicWitnessStrictBoundaryLogForms
import MumfordUpstream.ClosedSubschemeOffOpen

/-! The three compact logarithmic terms have the expected equations
on the same affine étale crossing chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicDivisorOverlap AlgebraicExteriorModuleSheaf
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev X := witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD

/-- On the same chart, the strict and exceptional equations yield both
the product equation and the equation induced on the actual strict divisor. -/
theorem witnessCompactLogIdeals_affine {A : Type} [CommRing A] [Algebra ℂ A]
    (p : Spec (.of A) ⟶ (M h₀ h₁ hA hdet D hD).globalModel) [Etale p]
    (g t : A)
    (hg : (J h₀ h₁ hA hdet D hD).ker.comap p = (affineDivisorSchemeInclusion A g).ker)
    (ht : (E h₀ h₁ hA hdet D hD).comap p = (affineDivisorSchemeInclusion A t).ker) :
    (witnessCompactCrossingIdeal h₀ h₁ hA hdet D hD).comap p = (affineDivisorSchemeInclusion A (g*t)).ker ∧
      ∃ z : Spec (.of (hypersurfaceRing g)) ⟶ X h₀ h₁ hA hdet D hD,
        Etale z ∧ IsPullback (affineDivisorSchemeInclusion A g) z p (J h₀ h₁ hA hdet D hD) ∧
        (witnessStrictBoundaryIdeal h₀ h₁ hA hdet D hD).comap z =
          (affineDivisorSchemeInclusion (hypersurfaceRing g) (algebraMap A (hypersurfaceRing g) t)).ker := by
  let j := J h₀ h₁ hA hdet D hD
  let I := E h₀ h₁ hA hdet D hD
  let h := affineDivisorSchemeInclusion A g
  let : IsClosedImmersion j := inferInstanceAs
    (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)
  let : IsClosedImmersion h := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  constructor
  · rw [witnessCompactCrossingIdeal, pullbackIdeal_mul, hg, ht]
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker *
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g*t})))).ker
    rw [quotientSchemeIdeal_mul (A := CommRingCat.of A), Ideal.span_singleton_mul_span_singleton]
  let q := pullback.fst p j
  have hK : h.ker = q.ker := (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j p).trans hg |>.symm
  let e := closedImmersionsIso_of_sameKernel h q hK
  have he : e.hom ≫ q = h := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let z := e.hom ≫ pullback.snd p j
  let : Etale z := inferInstanceAs (Etale (e.hom ≫ pullback.snd p j))
  have hPb : IsPullback h z p j := by
    refine (IsPullback.of_hasPullback p j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change q ≫ 𝟙 _ = e.inv ≫ h
      rw [Category.comp_id, ← he, e.inv_hom_id_assoc]
    · change pullback.snd p j ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd p j
      rw [Category.comp_id, e.inv_hom_id_assoc]
    · simp
    · simp
  refine ⟨z,inferInstance,hPb,?_⟩
  change (I.comap j).comap z = _
  rw [← Scheme.IdealSheafData.comap_comp, ← hPb.w, Scheme.IdealSheafData.comap_comp, ht]
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap A (hypersurfaceRing g)))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
  rfl

#print axioms witnessCompactLogIdeals_affine

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
