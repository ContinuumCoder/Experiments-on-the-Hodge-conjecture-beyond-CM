import MumfordUpstream.CubicWitnessFiniteAlgebraicDoublePole
import MumfordUpstream.TopExteriorVolumeCoordinate

/-! The native top numerator is read in the ordered polynomial
volume frame on the finite affine chart containing both centres. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Open.RestrictedSectionBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private abbrev Z := cubicAmbientOverComplex
private abbrev M := witnessOriginalDoublePoleModule
private abbrev U := witnessFiniteAffineEmbedding ''ᵁ (⊤ : (affineComplexScheme NewtonAmbientRing).left.Opens)
private abbrev V := witnessOriginalFiniteOpen
private abbrev R := Γ(Z.left,U)

instance witnessFiniteOverComplex_isOpenImmersion : IsOpenImmersion witnessFiniteOverComplex.left :=
  inferInstanceAs (IsOpenImmersion witnessFiniteAffineEmbedding)

private def finiteSectionAlgEquiv : R ≃ₐ[ℂ] NewtonAmbientRing :=
  (Open.ExteriorPresheaf.openImageSectionAlgEquiv witnessFiniteOverComplex ⊤).trans
    (affineTopSectionAlgEquiv NewtonAmbientRing)

private def volumeCoordinate :=
  topExteriorVolumeCoordinate (CubicProjectiveForms.transportedPolynomialKaehlerBasis
    (A := CommAlgCat.of ℂ R) finiteSectionAlgEquiv)

private def finiteChartNumeratorOnImage : Γ(M,U) →ₗ[R] R :=
  (volumeCoordinate).toLinearMap.comp witnessFiniteDoublePoleExteriorNumerator.toLinearMap

private theorem image_top_eq : U = V := Scheme.Hom.image_top_eq_opensRange witnessFiniteAffineEmbedding

def witnessFiniteChartNumerator : Γ(M,V) →ₗ[Γ(cubicAmbientScheme,V)] Γ(cubicAmbientScheme,V) :=
  image_top_eq ▸ finiteChartNumeratorOnImage

def witnessFiniteOriginalVolumeFrame :
    Γ(M.restrict V.ι,⊤) →ₗ[Γ(V.toScheme,⊤)] Γ(V.toScheme,⊤) where
  toFun x := V.topIso.inv (witnessFiniteChartNumerator ((moduleRestrictTopIso M V).hom x))
  map_add' x y := by
    rw [map_add,map_add,map_add]
  map_smul' r x := by
    change V.topIso.inv (witnessFiniteChartNumerator ((moduleRestrictTopIso M V).hom (r • x))) = _
    rw [moduleRestrictTopIso_smul M V r x,map_smul]
    change V.topIso.inv (V.topIso.hom r *
      witnessFiniteChartNumerator ((moduleRestrictTopIso M V).hom x)) = _
    rw [map_mul]
    have hr := ConcreteCategory.congr_hom V.topIso.hom_inv_id r
    change V.topIso.inv (V.topIso.hom r) = r at hr
    rw [hr]
    rfl

#print axioms witnessFiniteOriginalVolumeFrame

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
