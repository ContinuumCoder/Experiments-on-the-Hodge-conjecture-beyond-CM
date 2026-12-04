import MumfordUpstream.AffineImageFlatKernel
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The scheme-theoretic image of an affine morphism is Cartesian under
flat affine scalar extension. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

theorem specMapKerTop {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) :
    RingHom.ker (Spec.map (CommRingCat.ofHom f)).appTop.hom =
      (RingHom.ker f).comap (Scheme.ΓSpecIso (.of R)).hom.hom := by
  rw [← RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality, RingHom.comap_ker]
  rfl

private theorem specMapKer_eq_quotient {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (J : Ideal R) (h : RingHom.ker f = J) :
    (Spec.map (CommRingCat.ofHom f)).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker := by
  apply Scheme.IdealSheafData.equivOfIsAffine.injective
  change (Spec.map (CommRingCat.ofHom f)).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker.ideal ⟨⊤, isAffineOpen_top _⟩
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  change RingHom.ker (Spec.map (CommRingCat.ofHom f)).appTop.hom =
    RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom
  rw [specMapKerTop, specMapKerTop, h, Ideal.mk_ker]

private def specImageQuotientIso {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (J : Ideal R) (h : RingHom.ker f = J) :
    (Spec.map (CommRingCat.ofHom f)).image ≅ Spec (.of (R ⧸ J)) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact (eqToIso (congrArg Scheme.IdealSheafData.subscheme (specMapKer_eq_quotient f J h))).trans
    (asIso q.toImage).symm

private theorem subscheme_eqToHom_ι {X : Scheme.{0}} (I J : X.IdealSheafData) (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ J.subschemeι = I.subschemeι := by
  subst J
  simp

private theorem specImageQuotientIso_immersion {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (J : Ideal R) (h : RingHom.ker f = J) :
    (specImageQuotientIso f J h).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      (Spec.map (CommRingCat.ofHom f)).imageι := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let H := specMapKer_eq_quotient f J h
  let e := asIso q.toImage
  have hq : e.inv ≫ q = q.imageι :=
    (congrArg (e.inv ≫ ·) q.toImage_imageι.symm).trans (e.inv_hom_id_assoc _)
  change (eqToHom (congrArg Scheme.IdealSheafData.subscheme H) ≫ e.inv) ≫ q = _
  rw [Category.assoc, hq]
  change eqToHom (congrArg Scheme.IdealSheafData.subscheme H) ≫ q.ker.subschemeι =
    (Spec.map (CommRingCat.ofHom f)).ker.subschemeι
  exact subscheme_eqToHom_ι _ _ H

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def affineQuotientPullbackIso (I : Ideal R) :
    Spec (.of (S ⧸ I.map (algebraMap R S))) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  Scheme.Spec.mapIso (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toRingEquiv.toCommRingCatIso.symm.op ≪≫
    (pullbackSpecIso R S (R ⧸ I)).symm

@[reassoc] theorem affineQuotientPullbackIso_fst (I : Ideal R) :
    (affineQuotientPullbackIso (S := S) I).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap R S)))) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  change (Spec.map e.toRingEquiv.toCommRingCatIso.inv ≫ (pullbackSpecIso R S (R ⧸ I)).inv) ≫
    pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact e.symm.commutes

/-- Flat base extension commutes with the scheme images of the actual
affine morphisms represented by the two algebra structure maps. -/
theorem affineSchemeImage_flat_isPullback
    (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Module.Flat R S] :
    let V := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let W := Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))
    ∃ u : W.image ⟶ V.image,
      IsPullback u W.imageι V.imageι (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let V := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let W := Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))
  let I := RingHom.ker (algebraMap R A)
  let J := I.map (algebraMap R S)
  let E := specImageQuotientIso (algebraMap R A) I rfl
  let F := specImageQuotientIso (algebraMap S (S ⊗[R] A)) J (affineImage_ker_flat R S A)
  let q := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let r := Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))
  have hE : E.hom ≫ r = V.imageι := specImageQuotientIso_immersion _ _ _
  have hF : F.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = W.imageι :=
    specImageQuotientIso_immersion _ _ _
  let G := F ≪≫ affineQuotientPullbackIso (S := S) I
  let u := G.hom ≫ pullback.snd q r ≫ E.inv
  have hw : G.hom ≫ pullback.fst q r = W.imageι := by
    change (F.hom ≫ (affineQuotientPullbackIso (S := S) I).hom) ≫ pullback.fst q r = _
    calc
      _ = F.hom ≫ ((affineQuotientPullbackIso (S := S) I).hom ≫ pullback.fst q r) := Category.assoc _ _ _
      _ = _ := (congrArg (F.hom ≫ ·) (affineQuotientPullbackIso_fst (S := S) I)).trans hF
  have he : E.inv ≫ V.imageι = r := by
    rw [← hE, E.inv_hom_id_assoc]
  use u
  let pr := (IsPullback.of_hasPullback q r).flip
  refine pr.of_iso G.symm E.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change pullback.snd q r ≫ E.inv = G.inv ≫ G.hom ≫ pullback.snd q r ≫ E.inv
    rw [G.inv_hom_id_assoc]
  · change pullback.fst q r ≫ 𝟙 _ = G.inv ≫ W.imageι
    rw [Category.comp_id, ← hw, G.inv_hom_id_assoc]
  · change r ≫ 𝟙 _ = E.inv ≫ V.imageι
    rw [Category.comp_id, he]
  · change q ≫ 𝟙 _ = 𝟙 _ ≫ q
    simp

/-- In a Cartesian square with affine base, affine source and affine flat
change of base, the kernel ideal sheaf is the pullback of the original
kernel ideal sheaf. The upper-left scheme is given by the Cartesian square. -/
theorem affineKernel_flat_comap
    {R S A : CommRingCat.{0}} {X : Scheme.{0}}
    (f : R ⟶ A) (g : R ⟶ S)
    {u : X ⟶ Spec A} {v : X ⟶ Spec S}
    (H : IsPullback u v (Spec.map f) (Spec.map g)) [Flat (Spec.map g)] :
    (Spec.map f).ker.comap (Spec.map g) = v.ker := by
  let : Algebra R S := g.hom.toAlgebra
  let : Algebra R A := f.hom.toAlgebra
  have hg : (algebraMap R S).Flat := (Flat.SpecMap_iff (f := g)).mp inferInstance
  let : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hg
  let F := Spec.map f
  let G := Spec.map g
  let W := Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] A)))
  obtain ⟨s, hs⟩ := affineSchemeImage_flat_isPullback R S A
  let E : Spec (.of (S ⊗[R] A)) ≅ X := (pullbackSpecIso R S A).symm ≪≫ H.flip.isoPullback.symm
  have hE : E.hom ≫ v = W := by
    change ((pullbackSpecIso R S A).inv ≫ H.flip.isoPullback.inv) ≫ v = _
    rw [Category.assoc, H.flip.isoPullback_inv_fst]
    change (pullbackSpecIso R S A).inv ≫ pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) = _
    exact pullbackSpecIso_inv_fst' R S A
  have hW : W.ker = v.ker := by
    rw [← hE, Scheme.Hom.ker_comp_of_isIso]
  have hs' : IsPullback s W.imageι F.imageι G := hs
  change F.ker.comap G = _
  rw [← hW, ← Scheme.IdealSheafData.ker_subschemeι F.ker,
    ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  change (pullback.fst G F.imageι).ker = _
  rw [← hs'.flip.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_subschemeι W.ker

#print axioms affineSchemeImage_flat_isPullback
#print axioms affineKernel_flat_comap

end

end MumfordUpstream
