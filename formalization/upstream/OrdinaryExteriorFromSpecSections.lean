import MumfordUpstream.AffineSpecModuleSections
import MumfordUpstream.AffineOrdinaryExteriorSections
import MumfordUpstream.AlgebraicExteriorOpenPushforward

/-! The canonical ordinary exterior comparison on an affine chart sends
the original local algebraic coefficients to those of its affine spectrum. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable (Y : Over complexBase) {U : Y.left.Opens} (hU : IsAffineOpen U)

private abbrev A : CommRingCat.{0} := Γ(Y.left,U)
private abbrev X : Over complexBase := affineComplexScheme (A (U := U))

def overAffineFromSpec : X Y (U := U) ⟶ Y :=
  Over.homMk hU.fromSpec (specSectionScalarMap_fromSpec Y.hom U hU).symm

instance affineFromSpec_isOpenImmersion : IsOpenImmersion (overAffineFromSpec Y hU).left :=
  inferInstanceAs (IsOpenImmersion hU.fromSpec)

private theorem fromSpec_coefficientHom :
    let f := overAffineFromSpec Y hU
    let p := (eqToHom (fromSpec_image_top hU)).op
    (Open.ExteriorPresheaf.openImageSectionAlgHom f ⊤).comp (sectionRestriction Y p) =
      (affineTopSectionAlgEquiv (A (U := U))).symm.toAlgHom := by
  intro f p
  let g := hU.fromSpec
  have hG : g.appLE U ⊤ hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso (A (U := U))).inv := by
    rw [Scheme.Hom.appLE,hU.fromSpec_app_self,Category.assoc,← Functor.map_comp]
    simp
  have h := Scheme.Hom.appLE_appIso_inv g (V := ⊤) hU.fromSpec_preimage_self.ge
  rw [hG] at h
  have h' : (Scheme.ΓSpecIso (A (U := U))).inv ≫ (g.appIso ⊤).inv =
      Y.left.presheaf.map p := by
    refine h.trans ?_
    congr 1
  have h'' : Y.left.presheaf.map p ≫ (g.appIso ⊤).hom =
      (Scheme.ΓSpecIso (A (U := U))).inv := by
    rw [← h',Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply AlgHom.ext
  intro a
  exact ConcreteCategory.congr_hom h'' a

theorem fromSpecModuleSectionsEquiv_naturality (M N : Y.left.Modules) (a : M ⟶ N)
    (m : (moduleSpecΓFunctor (R := A (U := U))).obj (M.restrict hU.fromSpec)) :
    fromSpecModuleSectionsEquiv hU N
      ((moduleSpecΓFunctor (R := A (U := U))).map
        ((Scheme.Modules.restrictFunctor hU.fromSpec).map a) m) =
      a.val.app (op U) (fromSpecModuleSectionsEquiv hU M m) := by
  exact (PresheafOfModules.naturality_apply a.val
    (eqToHom (fromSpec_image_top hU).symm).op m).symm

theorem nativeExteriorSection_fromSpec (q : ℕ) (w : ⋀[(A (U := U))]^q Ω[(A (U := U))⁄ℂ]) :
    let f := overAffineFromSpec Y hU
    let M := exteriorModuleSheaf Y q
    (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom.val.app (op ⊤)
      ((fromSpecModuleSectionsEquiv hU M).symm (nativeExteriorSection Y q U w)) =
        affineOrdinaryExteriorSection (A (U := U)) q w := by
  intro f M
  let W := f.left ''ᵁ (⊤ : (X Y (U := U)).left.Opens)
  let h := fromSpec_image_top hU
  let p : op U ⟶ op W := (eqToHom h).op
  let P := exteriorModulePresheaf Y q
  let e := Exterior.OpenSheaf.exteriorOpenSheafIso f q
  change e.hom.val.app (op ⊤) (M.val.map p (nativeExteriorSection Y q U w)) = _
  have hp : M.val.map p (nativeExteriorSection Y q U w) = nativeExteriorSection Y q W (P.map p w) :=
    (PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)).unit.app P) p w).symm
  rw [hp]
  refine (nativeExteriorSection_openImmersion f q ⊤ (P.map p w)).trans ?_
  unfold affineOrdinaryExteriorSection
  apply congrArg (nativeExteriorSection (X Y) q ⊤)
  let ψ := CommAlgCat.ofHom (Open.ExteriorPresheaf.openImageSectionAlgHom f ⊤)
  let φ := CommAlgCat.ofHom (sectionRestriction Y p)
  change formsMap ψ q (formsMap φ q w) =
    formsMap (CommAlgCat.ofHom (affineTopSectionAlgEquiv (A (U := U))).symm.toAlgHom) q w
  rw [← formsMap_comp]
  exact congrArg (fun α => formsMap (CommAlgCat.ofHom α) q w) (fromSpec_coefficientHom Y hU)

#print axioms fromSpecModuleSectionsEquiv_naturality
#print axioms nativeExteriorSection_fromSpec

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
