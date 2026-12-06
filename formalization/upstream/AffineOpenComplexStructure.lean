import MumfordUpstream.SmoothAffineFormBasis

/-! The complex structure and smooth coordinate algebra of a Zariski affine open. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

theorem affineFromSpec_complexStructure (Y : Over complexBase) {U : Y.left.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(Y.left,U))) := by
  have h := (isAffineOpen_top complexBase).SpecMap_appLE_fromSpec Y.hom hU (by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp] at h
  exact h.symm

theorem affineFromSpec_ringSmooth (Y : Over complexBase) [Smooth Y.hom]
    {U : Y.left.Opens} (hU : IsAffineOpen U) : Algebra.Smooth ℂ Γ(Y.left,U) :=
  RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap ℂ Γ(Y.left,U)))).mp
    (affineFromSpec_complexStructure Y hU ▸ inferInstanceAs (Smooth (hU.fromSpec ≫ Y.hom))))

end
end MumfordUpstream
