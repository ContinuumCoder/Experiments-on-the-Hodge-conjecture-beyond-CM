import OAI.AlgebraicGeometry.SheafCohomology.Projective.ModuleCompositionEvaluation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorFrameSections

/-! # Evaluation of the tensor unit on local sections -/

namespace MumfordUpstream.CubicProjectiveTensorUnit

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
  Monoidal.Scheme.Modules.monoidalCategory X

set_option backward.isDefEq.respectTransparency false in
local instance (X : Scheme.{0}) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).IsLocalization
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)) := by
  change (PresheafOfModules.sheafification (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
    X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsLocalization
      (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
        X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj))
  infer_instance

local instance (X : Scheme.{0}) :
    (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)).IsMonoidal := by
  change (OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
    X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsMonoidal
  infer_instance

local instance (X : Scheme.{0}) : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).Monoidal :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory
    (L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))
    (W := OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj))
    (Iso.refl _)).Monoidal)

def tensorStructureUnitIso {X : Scheme.{0}} (M : X.Modules) :
    M ⊗ Invertible.Scheme.Modules.unitObj X ≅ M :=
  (Iso.refl M ⊗ᵢ (TensorSections.monoidalUnitObjIso X).symm) ≪≫ ρ_ M

theorem tensorStructureUnitIso_inv_natural {X : Scheme.{0}} {M N : X.Modules} (f : M ⟶ N) :
    f ≫ (tensorStructureUnitIso N).inv =
      (tensorStructureUnitIso M).inv ≫ (f ⊗ₘ 𝟙 (Invertible.Scheme.Modules.unitObj X)) := by
  let u := TensorSections.monoidalUnitObjIso X
  have h : f ≫ (ρ_ N).inv = (ρ_ M).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ X.Modules)) := by
    rw [tensorHom_id, whiskerRight_id, Iso.inv_hom_id_assoc]
  change f ≫ ((ρ_ N).inv ≫ (𝟙 N ⊗ₘ u.hom)) =
    ((ρ_ M).inv ≫ (𝟙 M ⊗ₘ u.hom)) ≫ (f ⊗ₘ 𝟙 (Invertible.Scheme.Modules.unitObj X))
  rw [← Category.assoc f, h, Category.assoc, Category.assoc]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem comparison_comp_tensorStructureUnit {X : Scheme.{0}} (M : X.Modules) :
    (TensorSections.monoidalTensorObjIso M (Invertible.Scheme.Modules.unitObj X)).inv ≫
      (tensorStructureUnitIso M).hom =
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (ρ_ M.val).hom ≫
      (Invertible.Scheme.Modules.sheafifyValIso M).hom := by
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let : L.Monoidal := inferInstanceAs (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).Monoidal
  let O := Invertible.Scheme.Modules.unitObj X
  let c := Invertible.Scheme.Modules.sheafifyValIso M
  let u := TensorSections.monoidalUnitObjIso X
  have he : Functor.OplaxMonoidal.η L = 𝟙 _ := rfl
  have h := Functor.OplaxMonoidal.right_unitality_hom L M.val
  rw [he, whiskerLeft_id, Category.id_comp] at h
  have hc : (c.hom ⊗ₘ 𝟙 (𝟙_ X.Modules)) ≫ (ρ_ M).hom =
      (ρ_ (L.obj M.val)).hom ≫ c.hom :=
    (congrArg (fun q => q ≫ (ρ_ M).hom) (tensorHom_id c.hom (𝟙_ X.Modules))).trans
      (rightUnitor_naturality c.hom)
  change (Functor.OplaxMonoidal.δ L M.val O.val ≫ (c.hom ⊗ₘ u.hom)) ≫
      ((𝟙 M ⊗ₘ u.inv) ≫ (ρ_ M).hom) = L.map (ρ_ M.val).hom ≫ c.hom
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, u.hom_inv_id,
    hc, ← Category.assoc]
  exact congrArg (fun q => q ≫ c.hom) h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tensoring with the local section (1) followed by the canonical
unit identification is the identity on sections over every open. -/
theorem tensorStructureUnitIso_pure_section {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (x : Γ(M, U)) :
    (tensorStructureUnitIso M).hom.val.app (op U)
      (TensorSections.tensorSection M (Invertible.Scheme.Modules.unitObj X) U x (1 : Γ(X, U))) = x := by
  let O := Invertible.Scheme.Modules.unitObj X
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let y : (M.val ⊗ O.val).obj (op U) := x ⊗ₜ (1 : Γ(X, U))
  let p : Γ(Invertible.Scheme.Modules.tensorObj M O, U) :=
    (adj.unit.app (M.val ⊗ O.val)).app (op U) y
  have h := ModuleCompositionEvaluation.module_comp_eq_apply
    (TensorSections.monoidalTensorObjIso M O).inv (tensorStructureUnitIso M).hom
    (L.map (ρ_ M.val).hom) (Invertible.Scheme.Modules.sheafifyValIso M).hom
    (comparison_comp_tensorStructureUnit M) U p
  have hn := adj.unit.naturality (ρ_ M.val).hom
  have he := congrArg (fun q => q.app (op U) y) hn.symm
  erw [PresheafOfModules.comp_app, ModuleCat.comp_apply,
    PresheafOfModules.comp_app, ModuleCat.comp_apply] at he
  change (L.map (ρ_ M.val).hom).val.app (op U) p =
    (adj.unit.app M.val).app (op U) ((ρ_ M.val).hom.app (op U) y) at he
  have hy : (ρ_ M.val).hom.app (op U) y = x := by
    change (1 : Γ(X, U)) • x = x
    exact one_smul _ _
  exact h.trans ((congrArg _ (he.trans (congrArg ((adj.unit.app M.val).app (op U)) hy))).trans
    (TensorFrameSections.sheafifyValIso_hom_unit_apply M U x))

#print axioms tensorStructureUnitIso_pure_section

end

end MumfordUpstream.CubicProjectiveTensorUnit
