import MumfordUpstream.ClosedSubschemeOffOpen
import MumfordUpstream.AffineSchemeImageFlatBaseChange

/-! The closure of an affine morphism restricted to a principal open
commutes with flat affine base change, including the kernel ideal. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def affineLocalizationInclusion {R A : CommRingCat.{0}} (f : R ⟶ A) (x : R) :
    Spec (.of (Localization.Away (f.hom x))) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom ((algebraMap A (Localization.Away (f.hom x))).comp f.hom))

private theorem affineLocalizationInclusion_iso {R A : CommRingCat.{0}} (f : R ⟶ A) (x : R) :
    ∃ E : Spec (.of (Localization.Away (f.hom x))) ≅
        (Spec.map f ⁻¹ᵁ (PrimeSpectrum.basicOpen x : (Spec R).Opens)).toScheme,
      E.hom ≫ offOpenInclusion (Spec.map f) (PrimeSpectrum.basicOpen x) =
        affineLocalizationInclusion f x := by
  let q := Spec.map f
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen x
  let V : (Spec A).Opens := PrimeSpectrum.basicOpen (f.hom x)
  let Q := basicOpenIsoSpecAway (R := A) (f.hom x)
  let k := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f.hom x))))
  have hV : q ⁻¹ᵁ U = V := SpecMap_preimage_basicOpen f x
  let G := (Spec A).isoOfEq hV
  let E := Q.symm ≪≫ G.symm
  have hQ : Q.inv ≫ V.ι = k := by
    have hQ' : Q.hom ≫ k = V.ι := basicOpenIsoSpecAway_hom_SpecMap (R := A) (f.hom x)
    rw [← hQ', Iso.inv_hom_id_assoc]
  refine ⟨E, ?_⟩
  change (Q.inv ≫ G.inv) ≫ (q ⁻¹ᵁ U).ι ≫ q = _
  rw [Category.assoc, Scheme.isoOfEq_inv_ι_assoc _ hV, ← Category.assoc, hQ, ← Spec.map_comp]
  rfl

/-- An affine principal open in an affine source may be pulled back before
or after taking the scheme image, under a flat affine map. -/
theorem affineLocalizationKernel_flat_comap {R A B : CommRingCat.{0}}
    (f : R ⟶ A) (g : R ⟶ B) (x : R) [Flat (Spec.map g)] :
    let q := Spec.map f
    let u := Spec.map g
    let v := pullback.fst u q
    (affineLocalizationInclusion f x).ker.comap u =
      (offOpenInclusion v (u ⁻¹ᵁ (PrimeSpectrum.basicOpen x : (Spec R).Opens))).ker := by
  let q := Spec.map f
  let u := Spec.map g
  let v := pullback.fst u q
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen x
  let m := affineLocalizationInclusion f x
  obtain ⟨E, hE⟩ := affineLocalizationInclusion_iso f x
  have hE' : E.hom ≫ offOpenInclusion q U = m := hE
  obtain ⟨a, H⟩ := offOpenInclusion_pullback (IsPullback.of_hasPullback u q).flip U
  let n := offOpenInclusion v (u ⁻¹ᵁ U)
  have H' : IsPullback (a ≫ E.inv) n m u := by
    refine H.of_iso (Iso.refl _) E.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · change offOpenInclusion (pullback.fst u q) (u ⁻¹ᵁ U) ≫ 𝟙 _ = 𝟙 _ ≫ n
      rw [Category.comp_id, Category.id_comp]
    · change offOpenInclusion q U ≫ 𝟙 _ = E.inv ≫ m
      rw [Category.comp_id]
      exact (E.inv_hom_id_assoc (offOpenInclusion q U)).symm.trans (congrArg (E.inv ≫ ·) hE')
    · simp
  exact affineKernel_flat_comap _ g H'

/-- Two affine presentations with the same pulled-back closed subscheme
and the same exceptional complement give the same strict image ideal. -/
theorem affineLocalizationKernel_same
    {R R' A A' B : CommRingCat.{0}} (q : R ⟶ A) (q' : R' ⟶ A')
    (g : R ⟶ B) (g' : R' ⟶ B) (x : R) (x' : R')
    [IsClosedImmersion (Spec.map q)] [IsClosedImmersion (Spec.map q')]
    [Flat (Spec.map g)] [Flat (Spec.map g')]
    (hC : (Spec.map q).ker.comap (Spec.map g) = (Spec.map q').ker.comap (Spec.map g'))
    (hU : (Spec.map g) ⁻¹ᵁ (PrimeSpectrum.basicOpen x : (Spec R).Opens) =
      (Spec.map g') ⁻¹ᵁ (PrimeSpectrum.basicOpen x' : (Spec R').Opens)) :
    (affineLocalizationInclusion q x).ker.comap (Spec.map g) =
      (affineLocalizationInclusion q' x').ker.comap (Spec.map g') := by
  let p := pullback.fst (Spec.map g) (Spec.map q)
  let p' := pullback.fst (Spec.map g') (Spec.map q')
  have hK : p.ker = p'.ker := by
    change (pullback.fst (Spec.map g) (Spec.map q)).ker =
      (pullback.fst (Spec.map g') (Spec.map q')).ker
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, hC]
  have h₁ := affineLocalizationKernel_flat_comap q g x
  have h₂ := affineLocalizationKernel_flat_comap q' g' x'
  change _ = (offOpenInclusion p ((Spec.map g) ⁻¹ᵁ (PrimeSpectrum.basicOpen x : (Spec R).Opens))).ker at h₁
  change _ = (offOpenInclusion p' ((Spec.map g') ⁻¹ᵁ (PrimeSpectrum.basicOpen x' : (Spec R').Opens))).ker at h₂
  rw [h₁, h₂, hU]
  exact offOpenInclusion_ker_eq p p' hK _

#print axioms affineLocalizationKernel_flat_comap
#print axioms affineLocalizationKernel_same

end

end MumfordUpstream
