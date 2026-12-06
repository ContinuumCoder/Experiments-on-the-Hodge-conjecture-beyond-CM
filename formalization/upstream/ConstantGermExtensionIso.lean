import MumfordUpstream.ClosedConstantExtension
import MumfordUpstream.GermExtensionByZero

/-! On locally constant functions, vanishing on the closed subset and
vanishing of germs along that subset define the same extension by zero. -/

namespace Mumford.ConstantGermExtensionIso

open OAI CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.GermExtensionByZero
open TopCat.Presheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} (E : Set X)

private theorem locallyConstant_germ_eq_zero (U : Opens X) (x : U)
    (s : LocallyConstant U ℂ) :
    germ (locallyConstantPresheaf X) U x.val x.property s = 0 ↔ s x = 0 := by
  rw [OAI.AlgebraicTopology.Cohomology.Singular.StalkExactnessAt.germ_eq_zero_iff_locally_zero]
  constructor
  · rintro ⟨V,hV,j,hj⟩
    exact congrArg (fun q : LocallyConstant V ℂ => q ⟨x.val,hV⟩) hj
  · intro h
    let P : Set U := {y | s y = 0}
    have hP : IsOpen P := s.isLocallyConstant.isOpen_fiber 0
    obtain ⟨W,hW,hPW⟩ := isOpen_induced_iff.mp hP
    let V : Opens X := U ⊓ ⟨W,hW⟩
    have hxW : x.val ∈ W := by
      have hx : x ∈ P := h
      rwa [← hPW] at hx
    let j : V ⟶ U := homOfLE inf_le_left
    refine ⟨V,⟨x.property,hxW⟩,j,?_⟩
    apply LocallyConstant.ext
    intro y
    change (⟨y.val,y.property.1⟩ : U) ∈ P
    rw [← hPW]
    exact y.property.2

private theorem restriction_app_zero_iff (U : Opens X) (s : LocallyConstant U ℂ) :
    (Mumford.ClosedConstantExtension.restriction E).hom.app (op U) s = 0 ↔
      ∀ x : U, x.val ∈ E → s x = 0 := by
  let W := (Opens.map (Mumford.ClosedConstantExtension.inclusion E)).obj U
  constructor
  · intro h x hx
    exact congrArg (fun q : LocallyConstant W ℂ => q ⟨⟨x.val,hx⟩,x.property⟩) h
  · intro h
    apply LocallyConstant.ext
    intro y
    exact h ⟨y.val.val,y.property⟩ y.val.property

private theorem boundary_app_zero_iff (U : Opens X) (s : LocallyConstant U ℂ) :
    ((boundaryGerms E).app (locallyConstantSheaf X)).hom.app (op U) s = 0 ↔
      ∀ x : U, x.val ∈ E → s x = 0 := by
  classical
  constructor
  · intro h x hx
    have hh := congrFun h x
    rw [boundaryGerms_app, ite_eq_left hx] at hh
    exact (locallyConstant_germ_eq_zero U x s).1 hh
  · intro h
    funext x
    by_cases hx : x.val ∈ E
    · rw [boundaryGerms_app, ite_eq_left hx]
      exact (locallyConstant_germ_eq_zero U x s).2 (h x hx)
    · rw [boundaryGerms_app, ite_eq_right hx]
      rfl

private theorem comp_restriction_zero_iff_comp_boundary_zero {F : Sheaves (X := X)}
    (a : F ⟶ locallyConstantSheaf X) :
    a ≫ Mumford.ClosedConstantExtension.restriction E = 0 ↔
      a ≫ (boundaryGerms E).app (locallyConstantSheaf X) = 0 := by
  constructor
  · intro h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have hh := ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app U) h) s
    exact (boundary_app_zero_iff E U.unop _).2
      ((restriction_app_zero_iff E U.unop _).1 hh)
  · intro h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    have hh := ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app U) h) s
    exact (restriction_app_zero_iff E U.unop _).2
      ((boundary_app_zero_iff E U.unop _).1 hh)

/-- Both constructions give the same constant sheaf extension by zero,
with the same inclusion in the ambient constant sheaf. -/
def constantKernelIso :
    Mumford.ClosedConstantExtension.extensionByZero E ≅
      (extensionFunctor E).obj (locallyConstantSheaf X) where
  hom :=
    kernel.lift _ (kernel.ι (Mumford.ClosedConstantExtension.restriction E))
      ((comp_restriction_zero_iff_comp_boundary_zero E _).1 (kernel.condition _))
  inv :=
    kernel.lift _ (kernel.ι ((boundaryGerms E).app (locallyConstantSheaf X)))
      ((comp_restriction_zero_iff_comp_boundary_zero E _).2 (kernel.condition _))
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (Mumford.ClosedConstantExtension.restriction E))).mp
    simp
  inv_hom_id := by
    apply (cancel_mono (kernel.ι ((boundaryGerms E).app (locallyConstantSheaf X)))).mp
    simp

#print axioms constantKernelIso

end
end Mumford.ConstantGermExtensionIso
