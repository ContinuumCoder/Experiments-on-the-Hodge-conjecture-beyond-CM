import MumfordUpstream.AffineOpenSchemeIdealCoordinates
import MumfordUpstream.CubicAlgebraicDivisorOverlap
import MumfordUpstream.AlgebraicAffineCartierSections

/-! The principal quotient of an actual affine chart embeds as an open
in the divisor. Smoothness and integrality therefore descend to that
quotient ring from the actual divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Cubic CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {Y : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i]
  (U : Y.left.affineOpens)

private abbrev A := Γ(Y.left,U.1)
local instance affineCoordinateComplex : Algebra ℂ (A U) :=
  specSectionScalarAlgebra Y.hom U.1

variable (g : A U) (hg : i.ker.ideal U = Ideal.span {g})

private abbrev c := affineDivisorSchemeInclusion (A U) g
private abbrev f := U.2.fromSpec
private abbrev P := pullback.fst (f U) i

local instance principalQuotientClosed : IsClosedImmersion (c U g) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

include hg in
private theorem quotientKernel : (c U g).ker = (P i U).ker := by
  have he : i.ker.comap (f U) = (c U g).ker := by
    rw [ideal_comap_fromSpec_eq_affineQuotient U i.ker,hg]
    rfl
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact he.symm

private def quotientIso : (Spec (.of (hypersurfaceRing g))) ≅ pullback (f U) i :=
  closedImmersionsIso_of_sameKernel (c U g) (P i U) (quotientKernel i U g hg)

def affineCartierDivisorOpen : (Spec (.of (hypersurfaceRing g))) ⟶ D :=
  (quotientIso i U g hg).hom ≫ pullback.snd (f U) i

instance affineCartierDivisorOpen_isOpenImmersion : IsOpenImmersion (affineCartierDivisorOpen i U g hg) :=
  inferInstanceAs (IsOpenImmersion ((quotientIso i U g hg).hom ≫ pullback.snd (f U) i))

theorem affineCartierDivisorOpen_cartesian :
    IsPullback (c U g) (affineCartierDivisorOpen i U g hg) (f U) i := by
  let e := quotientIso i U g hg
  have hE : e.hom ≫ P i U = c U g :=
    closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  refine (IsPullback.of_hasPullback (f U) i).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · change P i U ≫ 𝟙 _ = e.inv ≫ c U g
    rw [Category.comp_id,← hE,e.inv_hom_id_assoc]
  · change pullback.snd (f U) i ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd (f U) i
    rw [Category.comp_id,e.inv_hom_id_assoc]
  · simp
  · simp

theorem affineCartierDivisorOpen_over :
    affineCartierDivisorOpen i U g hg ≫ i ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (hypersurfaceRing g))) := by
  have h := (affineCartierDivisorOpen_cartesian i U g hg).w
  rw [← Category.assoc,← h,Category.assoc,
    (specSectionScalarMap_fromSpec Y.hom U.1 U.2).symm]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (A U))) = _
  rw [← Spec.map_comp]
  rfl

include hg in
theorem affineCartierDivisorOpen_ringProperties [IsIntegral D] [Smooth (i ≫ Y.hom)]
    [Nonempty (Spec (.of (hypersurfaceRing g)))] :
    IsDomain (hypersurfaceRing g) ∧ Algebra.Smooth ℂ (hypersurfaceRing g) := by
  let B := hypersurfaceRing g
  let a := affineCartierDivisorOpen i U g hg
  let : IsIntegral (Spec (.of B)) := isIntegral_of_isOpenImmersion a
  constructor
  · exact (affine_isIntegral_iff (.of B)).mp inferInstance
  · apply RingHom.smooth_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap ℂ B))).mp
    exact (affineCartierDivisorOpen_over i U g hg) ▸
      (inferInstance : Smooth (a ≫ i ≫ Y.hom))

#print axioms affineCartierDivisorOpen_cartesian
#print axioms affineCartierDivisorOpen_ringProperties

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
