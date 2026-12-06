import MumfordUpstream.ProperStrictTransform
import MumfordUpstream.AffineKernelOffPrincipalOpen

/-! On an affine chart the strict image is computed by localizing the cubic quotient at the boundary equation. -/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits
open MumfordUpstream MumfordUpstream.CubicAlgebraicDivisorOverlap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X Y M : Scheme.{0}} (p : M ⟶ X) (i : Y ⟶ X) (U : X.Opens)

private abbrev q {B : Type} [CommRing B] (I : Ideal B) := CommRingCat.ofHom (Ideal.Quotient.mk I)

/-- The localized kernel on an actual affine chart agrees with the pullback
of the compact strict transform's ideal sheaf. -/
theorem strictTransform_affine_kernel {B : Type} [CommRing B]
    (j : Spec (CommRingCat.of B) ⟶ M) [IsOpenImmersion j]
    (I : Ideal B) (s : B)
    (l : Spec (CommRingCat.of (B ⧸ I)) ⟶ pullback p i)
    (hl : IsPullback l (Spec.map (q I)) (pullback.fst p i) j)
    (hs : (j ≫ p) ⁻¹ᵁ U = PrimeSpectrum.basicOpen s)
    [QuasiCompact (strictTransformParameter p i U)] :
    (strictTransformInclusion p i U).ker.comap j = (affineLocalizationInclusion (q I) s).ker := by
  let V := strictTransformOffOpen p i U
  let e := Ideal.Quotient.mk I s
  let W := Spec (CommRingCat.of (B ⧸ I))
  let W₀ : W.Opens := PrimeSpectrum.basicOpen e
  have hV : l ⁻¹ᵁ V = W₀ := by
    change l ⁻¹ᵁ ((pullback.fst p i ≫ p) ⁻¹ᵁ U) = _
    rw [← Scheme.Hom.comp_preimage,← Category.assoc,hl.w,Category.assoc,Scheme.Hom.comp_preimage,hs]
    exact SpecMap_preimage_basicOpen (q I) s
  let Q := basicOpenIsoSpecAway (R := CommRingCat.of (B ⧸ I)) e
  let E := W.isoOfEq hV
  let G := Q.symm ≪≫ E.symm
  let v : Spec (CommRingCat.of (Localization.Away e)) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ I) (Localization.Away e)))
  let r := G.hom ≫ (l ∣_ V)
  have hF : G.hom ≫ (l ⁻¹ᵁ V).ι = v := by
    change (Q.inv ≫ E.inv) ≫ (l ⁻¹ᵁ V).ι = _
    rw [Category.assoc,Scheme.isoOfEq_inv_ι _ hV]
    have hQ : Q.hom ≫ v = W₀.ι := basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (B ⧸ I)) e
    calc
      Q.inv ≫ W₀.ι = Q.inv ≫ Q.hom ≫ v := congrArg (Q.inv ≫ ·) hQ.symm
      _ = v := Q.inv_hom_id_assoc v
  have hp : IsPullback r v V.ι l := by
    refine (isPullback_morphismRestrict l V).of_iso G.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (l ∣_ V) ≫ 𝟙 _ = G.inv ≫ G.hom ≫ (l ∣_ V)
      rw [Category.comp_id,Iso.inv_hom_id_assoc]
    · change (l ⁻¹ᵁ V).ι ≫ 𝟙 _ = G.inv ≫ v
      rw [Category.comp_id,← hF,Iso.inv_hom_id_assoc]
    · simp
    · simp
  have h : IsPullback r (affineLocalizationInclusion (q I) s) (strictTransformParameter p i U) j := by
    have hv : affineLocalizationInclusion (q I) s = v ≫ Spec.map (q I) := by
      unfold affineLocalizationInclusion v
      rw [← Spec.map_comp]
      rfl
    rw [hv]
    exact hp.paste_vert hl
  obtain ⟨f,hf⟩ := schemeImage_openBaseChange (strictTransformParameter p i U)
    (affineLocalizationInclusion (q I) s) r j h.flip
  change (strictTransformParameter p i U).imageι.ker.comap j = (affineLocalizationInclusion (q I) s).ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,← hf.flip.isoPullback_inv_fst,
    Scheme.Hom.ker_comp_of_isIso,Scheme.IdealSheafData.ker_subschemeι]

#print axioms strictTransform_affine_kernel

end
end AlgebraicGeometry
