import MumfordUpstream.CubicProjectiveOpenTensorSections
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorSectionBilinear

/-! Global restriction to the divisor complement is normalized on
sections represented by powers of the local inverse equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open MumfordUpstream.CubicProjectiveOpenTensorSections MumfordUpstream.CubicProjectiveTensorUnit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local instance complementTensorMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev O := Invertible.Scheme.Modules.unitObj

private theorem unitTensor_apply_smul {X : Scheme.{0}} (M : X.Modules) (W : X.Opens)
    (x : Γ(M,W)) (r : Γ(X,W)) :
    (tensorStructureUnitIso M).hom.val.app (op W)
      (TensorSections.tensorSection M (O X) W x r) = r • x := by
  let f := (tensorStructureUnitIso M).hom.val.app (op W)
  have h : r • (1 : Γ(X,W)) = r := mul_one r
  have hr : TensorSections.tensorSection M (O X) W x r =
      r • TensorSections.tensorSection M (O X) W x (1 : Γ(X,W)) :=
    (congrArg (TensorSections.tensorSection M (O X) W x) h.symm).trans
      (TensorSectionBilinear.tensorSection_smul_right M (O X) W r x (1 : Γ(X,W)))
  change f _ = _
  rw [hr,map_smul]
  exact congrArg (fun z : Γ(M,W) => r • z) (tensorStructureUnitIso_pure_section M W x)

private theorem restrictTensor_hom_pure {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M N : X.Modules) (W : Y.Opens) (x : Γ(M,f ''ᵁ W)) (y : Γ(N,f ''ᵁ W)) :
    (restrictTensorSectionIso f M N).hom.val.app (op W) (TensorSections.tensorSection M N _ x y) =
      TensorSections.tensorSection (M.restrict f) (N.restrict f) W x y := by
  let E := restrictTensorSectionIso f M N
  let q := TensorSections.tensorSection (M.restrict f) (N.restrict f) W x y
  exact (congrArg (fun s => E.hom.val.app (op W) s) (restrictTensorSectionIso_inv_pure f M N W x y).symm).trans
    (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E (op W) q)

/-- Restriction of two inverse Cartier factors using their common
complement frame. -/
def restrictDoubleTensorFrame {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M P : X.Modules) (g : P.restrict f ≅ O Y) : (M ⊗ (P ⊗ P)).restrict f ≅ M.restrict f :=
  restrictTensorSectionIso f M (P ⊗ P) ≪≫
    (Iso.refl (M.restrict f) ⊗ᵢ (restrictTensorSectionIso f P P ≪≫ (g ⊗ᵢ g) ≪≫ tensorStructureUnitIso (O Y))) ≪≫
    tensorStructureUnitIso (M.restrict f)

theorem restrictDoubleTensorFrame_pure {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M P : X.Modules) (g : P.restrict f ≅ O Y) (W : Y.Opens)
    (x : Γ(M,f ''ᵁ W)) (y : Γ(P,f ''ᵁ W)) (r : Γ(Y,W)) (h : g.hom.val.app (op W) y = r) :
    (restrictDoubleTensorFrame f M P g).hom.val.app (op W)
      (TensorSections.tensorSection M (P ⊗ P) _ x (TensorSections.tensorSection P P _ y y)) =
        r^2 • (show Γ(M.restrict f,W) from x) := by
  let A := M.restrict f
  let J := restrictTensorSectionIso f P P ≪≫ (g ⊗ᵢ g) ≪≫ tensorStructureUnitIso (O Y)
  let s := TensorSections.tensorSection P P (f ''ᵁ W) y y
  have hs : J.hom.val.app (op W) s = (r^2 : Γ(Y,W)) := by
    have H₁ := restrictTensor_hom_pure f P P W y y
    have H₂ := TensorFrameSections.tensorSection_map (X := Y) g.hom g.hom W y y
    change (tensorStructureUnitIso (O Y)).hom.val.app (op W)
      ((g.hom ⊗ₘ g.hom).val.app (op W) ((restrictTensorSectionIso f P P).hom.val.app (op W) s)) = _
    rw [H₁,H₂,h,unitTensor_apply_smul,pow_two]
    rfl
  have hx := restrictTensor_hom_pure f M (P ⊗ P) W x s
  have hmap := TensorFrameSections.tensorSection_map (X := Y) (𝟙 A) J.hom W x s
  change (tensorStructureUnitIso A).hom.val.app (op W)
    (((𝟙 A) ⊗ₘ J.hom).val.app (op W)
      ((restrictTensorSectionIso f M (P ⊗ P)).hom.val.app (op W) _)) = _
  rw [hx,hmap,hs]
  exact unitTensor_apply_smul A W x (r^2)

#print axioms restrictDoubleTensorFrame_pure

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
