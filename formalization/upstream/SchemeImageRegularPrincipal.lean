import OAI.AlgebraicGeometry.Resolution.Blowups.IdealSheaf.AffinePullback

/-! A Cartier equation whose support avoids a morphism remains
regular on its scheme-theoretic image. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem isUnit_section_of_basicOpen_eq {X : Scheme} {U : X.Opens}
    (s : Γ(X,U)) (h : X.basicOpen s = U) : IsUnit s := by
  have ha := X.toRingedSpace.isUnit_res_basicOpen s
  change IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le s)).op) s) at ha
  have e : (homOfLE (X.basicOpen_le s)).op = (eqToHom h).op := Subsingleton.elim _ _
  rw [e] at ha
  let f := X.presheaf.mapIso ((eqToIso h).op)
  have ha' : IsUnit (f.inv (f.hom s)) := ha.map f.inv.hom
  rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at ha'

theorem isRegular_imageEquation_of_avoids_idealSupport
    {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f] (I : X.IdealSheafData)
    (hAvoid : ∀ y : Y, f y ∉ I.support) (U : X.affineOpens)
    (t : Γ(X,U.1)) (ht : I.ideal U = Ideal.span {t}) :
    IsRegular (f.imageι.app U.1 t) := by
  let D := f.image
  let j := f.imageι
  let p := f.toImage
  let V := j ⁻¹ᵁ U.1
  let s := j.app U.1 t
  have hBasic : f ⁻¹ᵁ X.basicOpen t = f ⁻¹ᵁ U.1 := by
    apply le_antisymm (TopologicalSpace.Opens.map f.base |>.monotone (X.basicOpen_le t))
    intro y hy
    change f y ∈ U.1 at hy
    change f y ∈ X.basicOpen t
    by_contra hn
    apply hAvoid y
    apply (I.mem_support_iff_of_mem hy).mpr
    rw [ht, X.zeroLocus_span, X.zeroLocus_singleton]
    exact hn
  have hp : Y.basicOpen (p.app V s) = p ⁻¹ᵁ V := by
    rw [← Scheme.preimage_basicOpen, ← Scheme.preimage_basicOpen,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, f.toImage_imageι]
    exact hBasic
  have hu : IsUnit (p.app V s) := isUnit_section_of_basicOpen_eq _ hp
  have hinj := f.toImage_app_injective U
  refine ⟨?_,?_⟩
  · intro a b hab
    apply hinj
    apply hu.isRegular.left
    simpa only [map_mul] using congrArg (p.app V).hom hab
  · intro a b hab
    apply hinj
    apply hu.isRegular.right
    simpa only [map_mul] using congrArg (p.app V).hom hab

/-- Pulling a scheme ideal back between affine opens extends its
ordinary section ideal along the actual section ring map. -/
theorem pullbackIdeal_preimage_affine {X Y : Scheme.{0}} (I : X.IdealSheafData) (f : Y ⟶ X)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.1 V.1 hVU).hom :=
  IdealSheaf.AffinePullback.Construction.idealSheaf_comap_ideal_of_le I f U V hVU

theorem pullbackIdeal_mul {X Y : Scheme.{0}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    (I * J).comap f = I.comap f * J.comap f :=
  IdealSheaf.ProductPullback.Construction.idealSheaf_comap_mul I J f

theorem quotientSchemeIdeal_mul {A : CommRingCat.{0}} (I J : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker *
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker =
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I * J)))).ker :=
  (IdealSheaf.ProductRestriction.Construction.affineQuotientKernel_mul I J).symm

#print axioms isRegular_imageEquation_of_avoids_idealSupport
#print axioms pullbackIdeal_preimage_affine
#print axioms pullbackIdeal_mul
#print axioms quotientSchemeIdeal_mul

end
end MumfordUpstream
