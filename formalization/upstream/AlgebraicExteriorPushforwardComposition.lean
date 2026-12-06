import MumfordUpstream.AlgebraicExteriorToPushforward
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.PullbackComposition

/-! The structure-linear algebraic pullback of exterior forms
composes on the underlying algebraic direct images. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.PullbackComposition
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

attribute [local instance] sectionAlgebra

variable {X Y Z : Over complexBase} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ)

theorem exteriorModuleSheafToPushforward_comp :
    exteriorModuleSheafToPushforward g q ≫
      (Scheme.Modules.pushforward g.left).map (exteriorModuleSheafToPushforward f q) ≫
      (Scheme.Modules.pushforwardComp f.left g.left).hom.app (exteriorModuleSheaf X q) =
        exteriorModuleSheafToPushforward (f ≫ g) q := by
  let P (W : Over complexBase) := exteriorModulePresheaf W q
  let J (W : Over complexBase) :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 W.left.ringCatSheaf.obj)).unit.app (P W)
  let A := exteriorModuleSheafToPushforward g q
  let B := exteriorModuleSheafToPushforward f q
  let C := exteriorModuleSheafToPushforward (f ≫ g) q
  let e := (Scheme.Modules.pushforwardComp f.left g.left).hom.app (exteriorModuleSheaf X q)
  let G := Scheme.Modules.pushforward g.left
  let Q := (Scheme.Modules.pushforward (f ≫ g).left).obj (exteriorModuleSheaf X q)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)
  apply (adj.homEquiv (P Z) Q).injective
  rw [adj.homEquiv_unit,adj.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (A ≫ G.map B ≫ e).val.app U ((J Z).app U a) = C.val.app U ((J Z).app U a)
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,
    SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply]
  have ha := exteriorModuleSheafToPushforward_native g q U.unop a
  let u := CommAlgCat.ofHom (sectionPullback g U.unop)
  let v := CommAlgCat.ofHom (sectionPullback f (g.left ⁻¹ᵁ U.unop))
  let w := CommAlgCat.ofHom (sectionPullback (f ≫ g) U.unop)
  have h : u ≫ v = w := by
    apply CommAlgCat.hom_ext
    exact sectionPullback_comp f g U.unop
  let V := g.left ⁻¹ᵁ U.unop
  have hb := exteriorModuleSheafToPushforward_native f q V (formsMap u q a)
  have hc := exteriorModuleSheafToPushforward_native (f ≫ g) q U.unop a
  change e.app U.unop (B.app V (A.val.app U ((J Z).app U a))) = C.val.app U ((J Z).app U a)
  change _ = C.val.app (op U.unop) ((J Z).app (op U.unop) a)
  change A.val.app U ((J Z).app U a) = (J Y).app (op V) (formsMap u q a) at ha
  rw [ha]
  change e.app U.unop (B.val.app (op V) ((J Y).app (op V) (formsMap u q a))) = _
  rw [hb,hc]
  change ((Scheme.Modules.pushforwardComp f.left g.left).hom.app (exteriorModuleSheaf X q)).app
      U.unop ((J X).app (op (f.left ⁻¹ᵁ V)) (formsMap v q (formsMap u q a))) =
    (J X).app (op (f.left ⁻¹ᵁ V)) (formsMap w q a)
  rw [Scheme.Modules.pushforwardComp_hom_app_app]
  change (J X).app (op (f.left ⁻¹ᵁ V)) (formsMap v q (formsMap u q a)) = _
  rw [← formsMap_comp,h]

#print axioms exteriorModuleSheafToPushforward_comp

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
