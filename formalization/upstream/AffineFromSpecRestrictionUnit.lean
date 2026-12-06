import MumfordUpstream.OrdinaryExteriorFromSpecSections

/-! The module restriction unit on an affine open is its
actual affine section equivalence. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)

private abbrev f := hU.fromSpec
private abbrev E := f hU ⁻¹ᵁ U
private abbrev W := f hU ''ᵁ (⊤ : (Spec Γ(Y,U)).Opens)

theorem fromSpecModuleSectionsEquiv_symm_eq_restrictionUnit (M : Y.Modules)
    (z : M.val.obj (op U)) :
    (fromSpecModuleSectionsEquiv hU M).symm z =
      (M.restrict (f hU)).val.map (eqToHom (congrArg op hU.fromSpec_preimage_self))
        (((Scheme.Modules.restrictAdjunction (f hU)).unit.app M).val.app (op U) z) := by
  let V := f hU ''ᵁ E hU
  let r : V ≤ U := by
    rintro y ⟨x,hx,rfl⟩
    exact hx
  let j : op (E hU) ⟶ op (⊤ : (Spec Γ(Y,U)).Opens) :=
    eqToHom (congrArg op hU.fromSpec_preimage_self)
  have hu : (((Scheme.Modules.restrictAdjunction (f hU)).unit.app M).val.app (op U)) z =
      M.val.map (homOfLE r).op z := rfl
  let b := (f hU).opensFunctor
  change M.val.map (eqToHom (fromSpec_image_top hU)).op z =
    (M.restrict (f hU)).val.map j (((Scheme.Modules.restrictAdjunction (f hU)).unit.app M).val.app (op U) z)
  rw [hu]
  change M.val.map (eqToHom (fromSpec_image_top hU)).op z = M.val.map (b.map j.unop).op
    (M.val.map (homOfLE r).op z)
  rw [← PresheafOfModules.map_comp_apply]
  have h : (homOfLE r).op ≫ (b.map j.unop).op = (eqToHom (fromSpec_image_top hU)).op :=
    Subsingleton.elim _ _
  rw [h]

#print axioms fromSpecModuleSectionsEquiv_symm_eq_restrictionUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
