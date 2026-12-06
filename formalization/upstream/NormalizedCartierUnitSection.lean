import MumfordUpstream.CartierComplementAffineFrame
import MumfordUpstream.CubicProjectiveTensorUnit
import OAI.AlgebraicGeometry.SheafCohomology.Projective.ModuleCompositionEvaluation

/-! Dualizing the inclusion of a Cartier ideal gives the regular
section of its inverse line, normalized by the literal inclusion. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open CubicProjectiveTensorUnit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance normalizedCartierUnitMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance normalizedCartierUnitComm (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private abbrev S := Invertible.Scheme.Modules.unitObj
private abbrev P {X : Scheme.{0}} (M : X.Modules) := Dual.Scheme.Modules.dualObj M

def dualSectionOfHom {X : Scheme.{0}} {M : X.Modules} (i : M ⟶ S X) :
    𝟙_ X.Modules ⟶ P M :=
  (TensorSections.monoidalUnitObjIso X).hom ≫
    (Dual.Scheme.Modules.dualUnitObjIso (X := X)).inv ≫ Dual.Scheme.Modules.dualMapObj i

private theorem dualStructureUnit_inv_one {X : Scheme.{0}} (U : X.Opens) :
    (Dual.Scheme.Modules.dualUnitObjIso (X := X)).inv.val.app (op U) (1 : Γ(X,U)) = 𝟙 _ := by
  change (Dual.SheafOfModules.dualUnitSectionsEquiv X.ringCatSheaf U).symm (1 : Γ(X,U)) = 𝟙 _
  apply (Dual.SheafOfModules.dualUnitSectionsEquiv X.ringCatSheaf U).injective
  rw [Equiv.apply_symm_apply,Dual.SheafOfModules.dualUnitSectionsEquiv_apply]
  rfl

theorem dualSectionOfHom_unit_app {X : Scheme.{0}} {M : X.Modules} (i : M ⟶ S X) (U : X.Opens) :
    ((TensorSections.monoidalUnitObjIso X).inv ≫ dualSectionOfHom i).val.app
      (op U) (1 : Γ(X,U)) = i.over U := by
  simp only [dualSectionOfHom,Iso.inv_hom_id_assoc]
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,dualStructureUnit_inv_one]
  change i.over U ≫ 𝟙 _ = i.over U
  exact Category.comp_id _

theorem dualSectionOfHom_eval {X : Scheme.{0}} {M : X.Modules} (i : M ⟶ S X) :
    (M ◁ dualSectionOfHom i) ≫ TensorFrameSections.dualPairing M = (ρ_ M).hom ≫ i := by
  let e := TensorSections.monoidalUnitObjIso X
  let j := e.inv ≫ dualSectionOfHom i
  let T := tensorStructureUnitIso M
  apply (cancel_epi (ρ_ M).inv).mp
  rw [Iso.inv_hom_id_assoc]
  have h : (ρ_ M).inv ≫ (M ◁ dualSectionOfHom i) = T.inv ≫ (𝟙 M ⊗ₘ j) := by
    change (ρ_ M).inv ≫ (M ◁ dualSectionOfHom i) =
      ((ρ_ M).inv ≫ (𝟙 M ⊗ₘ e.hom)) ≫ (𝟙 M ⊗ₘ j)
    rw [Category.assoc,tensorHom_comp_tensorHom,Category.id_comp,show e.hom ≫ j = dualSectionOfHom i from
      e.hom_inv_id_assoc _,id_tensorHom]
  rw [reassoc_of% h]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let p := TensorSections.tensorSection M (S X) U.unop x (1 : Γ(X,U.unop))
  have hp : T.inv.val.app U x = p := by
    have h₀ := tensorStructureUnitIso_pure_section M U.unop x
    exact (congrArg (T.inv.val.app U) h₀).symm.trans
      (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT T.symm U p)
  change (T.inv ≫ (𝟙 M ⊗ₘ j) ≫ TensorFrameSections.dualPairing M).val.app U x = i.val.app U x
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,hp,
    SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply]
  rw [TensorFrameSections.tensorSection_map,dualSectionOfHom_unit_app]
  change (TensorFrameSections.dualPairing M).val.app U
    (TensorSections.tensorSection M (P M) U.unop x (i.over U.unop)) = _
  rw [TensorFrameSections.dualPairing_tensorSection,Evaluation.SheafOfModules.evalSection_eq,op_id,(M.val.map_id U)]
  rfl

#print axioms dualSectionOfHom_eval

end
end MumfordUpstream
