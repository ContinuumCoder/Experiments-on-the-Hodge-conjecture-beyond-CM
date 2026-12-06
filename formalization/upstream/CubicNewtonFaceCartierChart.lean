import MumfordUpstream.CubicNewtonCartierIdealOnFaces
import MumfordUpstream.CubicNewtonFaceExteriorToTorus
import MumfordUpstream.AffineCartierConormalUnitComparison

/-! On every affine face the actual reduced exceptional Cartier
divisor is the pullback cut out by the explicit exceptional monomial. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev X := witnessNewtonScheme
private abbrev I := newtonExceptionalIdeal
private abbrev Z := Over.mk witnessNewtonToComplex
private abbrev A (S : NewtonFace) := NewtonFaceRing S
private abbrev eqn (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :=
  faceHeightMonomial a exceptionalBoundaryHeight S ha

theorem newtonExceptionalIdeal_face_comap (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    I.comap (witnessNewtonFaceOpen S) = (affineDivisorSchemeInclusion (A S) (eqn S a ha)).ker := by
  let T := maximalFace a
  let r := newtonFaceScheme.map (homOfLE ha)
  have hr : r ≫ witnessNewtonFaceOpen T = witnessNewtonFaceOpen S := witnessNewtonFaceOpen_comp (homOfLE ha)
  rw [← hr, Scheme.IdealSheafData.comap_comp, newtonExceptionalIdeal_maximalFace_comap a]
  let : Algebra (A T) (A S) := (rayRingRestriction ha).toAlgebra
  change ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {eqn T a le_rfl})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap (A T) (A S))))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span {rayRingRestriction ha (eqn T a le_rfl)})))).ker = _
  rw [faceHeightMonomial_restrict]
  rfl

theorem newtonExceptionalIdeal_face_pullback (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    ∃ u : Spec (.of (hypersurfaceRing (eqn S a ha))) ⟶ I.subscheme,
      IsPullback (affineDivisorSchemeInclusion (A S) (eqn S a ha)) u (witnessNewtonFaceOpen S) I.subschemeι := by
  let p := witnessNewtonFaceOpen S
  let j := I.subschemeι
  let h := affineDivisorSchemeInclusion (A S) (eqn S a ha)
  let : IsClosedImmersion h := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let q := pullback.fst p j
  have hK : h.ker = q.ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
    exact (newtonExceptionalIdeal_face_comap S a ha).symm
  let e := closedImmersionsIso_of_sameKernel h q hK
  have he : e.hom ≫ q = h := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let u := e.hom ≫ pullback.snd p j
  refine ⟨u, (IsPullback.of_hasPullback p j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_⟩
  · change q ≫ 𝟙 _ = e.inv ≫ h
    rw [Category.comp_id, ← he, e.inv_hom_id_assoc]
  · change pullback.snd p j ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd p j
    rw [Category.comp_id, e.inv_hom_id_assoc]
  · change p ≫ 𝟙 _ = 𝟙 _ ≫ p
    simp
  · change j ≫ 𝟙 _ = 𝟙 _ ≫ j
    simp

/-- The sheafification unit of the actual conormal kernel is
bijective on every affine face of the Newton cover. -/
theorem newtonExceptionalConormalKernelUnit_bijective (q : ℕ) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) :
    Function.Bijective (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (kernel (conormalWedgePresheaf Z I.subschemeι q))).app (op (openFace S))) := by
  let f := witnessNewtonFaceOpen S
  let : Module.Free (A S) Ω[A S⁄ℂ] := newtonFaceRing_kaehlerFree S a ha
  have ht : IsRegular (eqn S a ha) := by
    let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
    have h := OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv
      e (newtonExceptionalSection S a ha) (newtonExceptionalSection_isRegular S a ha)
    change IsRegular (e (e.symm (eqn S a ha))) at h
    rwa [e.apply_symm_apply] at h
  obtain ⟨u,H⟩ := newtonExceptionalIdeal_face_pullback S a ha
  have h := conormalKernelUnit_bijective_of_affineCartierChart Z I.subschemeι f
    (eqn S a ha) ht (witnessNewtonFace_structure S) u H q
  have hU : f ''ᵁ (⊤ : (Spec (.of (A S))).Opens) = openFace S := f.image_top_eq_opensRange
  rwa [hU] at h

#print axioms newtonExceptionalIdeal_face_pullback
#print axioms newtonExceptionalConormalKernelUnit_bijective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
