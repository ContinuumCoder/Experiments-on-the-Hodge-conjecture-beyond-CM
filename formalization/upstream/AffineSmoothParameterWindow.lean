import MumfordUpstream.RelativeSmoothOpenRestriction
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

/-! Reading a smooth map into affine space as the corresponding
smooth homomorphism of coordinate algebras. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Limits Set
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev CS := Over (Spec (CommRingCat.of ℂ))

/-- An affine source window over an affine target chart determines
an actual homomorphism of complex coordinate algebras. -/
theorem exists_affineWindow_parameterHom {B : CS} {R P : Type} [CommRing R] [Algebra ℂ R]
    [CommRing P] [Algebra ℂ P] (j : affineSchemeOver ℂ R ⟶ B)
    (v : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion v.left]
    (hj : range j.left ⊆ range v.left) :
    ∃ a : P →ₐ[ℂ] R, affineAlgHomOverSpecEquiv ℂ P R a ≫ v = j := by
  let g := IsOpenImmersion.lift v.left j.left hj
  have hg : g ≫ v.left = j.left := IsOpenImmersion.lift_fac _ _ _
  let g' : affineSchemeOver ℂ R ⟶ affineSchemeOver ℂ P := Over.homMk g (by
    rw [← v.w,← Category.assoc,hg,j.w])
  let e := affineAlgHomOverSpecEquiv ℂ P R
  exact ⟨e.symm g',by
    rw [e.apply_symm_apply]
    exact Over.OverMorphism.ext hg⟩

/-- Smoothness of the actual scheme map through the parameter chart
is smoothness of the specified algebra homomorphism. -/
theorem affineWindow_parameterHom_smooth {B : CS} {R P : Type} [CommRing R] [Algebra ℂ R]
    [CommRing P] [Algebra ℂ P] (j : affineSchemeOver ℂ R ⟶ B)
    (v : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion v.left]
    (a : P →ₐ[ℂ] R) (ha : affineAlgHomOverSpecEquiv ℂ P R a ≫ v = j)
    (hj : Smooth j.left) : a.toRingHom.Smooth := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom a.toRingHom)).mp
  apply smooth_of_open_lift v.left j.left
  · exact congrArg Over.Hom.left ha
  · exact hj

#print axioms exists_affineWindow_parameterHom
#print axioms affineWindow_parameterHom_smooth

end
end MumfordUpstream.RelativeBoundaryCoordinates
