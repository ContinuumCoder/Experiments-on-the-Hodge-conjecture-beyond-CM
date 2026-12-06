import MumfordUpstream.AlgebraicExteriorSections
import MumfordUpstream.AlgebraicExteriorToPushforward

/-! The algebraic pullback along an open immersion is the adjoint of
the canonical identification of exterior sheaves under restriction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} (f : X ⟶ Y) [IsOpenImmersion f.left]

theorem exteriorModuleSheafToPushforward_eq_openAdjunct (q : ℕ) :
    (Scheme.Modules.restrictAdjunction f.left).homEquiv _ _ (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom =
      exteriorModuleSheafToPushforward f q := by
  let K := exteriorModuleSheaf Y q
  let P := exteriorModulePresheaf Y q
  let a := Scheme.Modules.restrictAdjunction f.left
  let e := Exterior.OpenSheaf.exteriorOpenSheafIso f q
  let sh := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  let M := (Scheme.Modules.pushforward f.left).obj (exteriorModuleSheaf X q)
  have ha : a.homEquiv K (exteriorModuleSheaf X q) e.hom =
      a.unit.app K ≫ (Scheme.Modules.pushforward f.left).map e.hom := a.homEquiv_unit _ _ _
  change a.homEquiv _ _ e.hom = _
  rw [ha]
  apply (sh.homEquiv P M).injective
  rw [sh.homEquiv_unit, sh.homEquiv_unit]
  apply PresheafOfModules.Hom.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro w
  let U := T.unop
  let W := f.left ⁻¹ᵁ U
  let V := f.left ''ᵁ W
  let h := f.left.image_preimage_le U
  let j := (homOfLE h).op
  let φ := sectionRestriction Y j
  let ψ := Open.ExteriorPresheaf.openImageSectionAlgHom f W
  have hm : (Y.left.presheaf.map j) ≫ (f.left.appIso W).hom = f.left.app U := by
    have hp : f.left.app U ≫ (f.left.appIso W).inv = Y.left.presheaf.map j := f.left.app_appIso_inv U
    rw [← hp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have he : CommAlgCat.ofHom φ ≫ CommAlgCat.ofHom ψ = CommAlgCat.ofHom (sectionPullback f U) := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact ConcreteCategory.congr_hom hm x
  change e.hom.val.app (op W) (K.presheaf.map j (nativeExteriorSection Y q U w)) =
    (exteriorModuleSheafToPushforward f q).val.app T (nativeExteriorSection Y q U w)
  calc
    _ = e.hom.val.app (op W) (nativeExteriorSection Y q V (P.map j w)) :=
      congrArg (e.hom.val.app (op W)) (nativeExteriorSection_restrict Y q h w)
    _ = nativeExteriorSection X q W (formsMap (CommAlgCat.ofHom ψ) q (formsMap (CommAlgCat.ofHom φ) q w)) :=
      nativeExteriorSection_openImmersion f q W (P.map j w)
    _ = nativeExteriorSection X q W (formsMap (CommAlgCat.ofHom (sectionPullback f U)) q w) := by
      rw [← formsMap_comp,he]
    _ = _ := (exteriorModuleSheafToPushforward_native f q U w).symm

#print axioms exteriorModuleSheafToPushforward_eq_openAdjunct

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
