import MumfordUpstream.CartierRegularPoleInsertion
import MumfordUpstream.DoubleSectionTensorCalculus

/-! On the divisor complement, the regular insertion followed by
the canonical double-pole frame is the identity on the coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory Opposite
open MumfordUpstream.CubicProjectiveTensorUnit
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6000

local instance doubleRegularMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance doubleRegularSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev S := Invertible.Scheme.Modules.unitObj

private theorem tensorStructureUnitIso_inv_app {X : Scheme.{0}} (M : X.Modules)
    (U : X.Opens) (x : Γ(M,U)) :
    (tensorStructureUnitIso M).inv.val.app (op U) x =
      TensorSections.tensorSection M (S X) U x (1 : Γ(X,U)) := by
  let T := tensorStructureUnitIso M
  let a := TensorSections.tensorSection M (S X) U x (1 : Γ(X,U))
  have h := tensorStructureUnitIso_pure_section M U x
  exact (congrArg (T.inv.val.app (op U)) h).symm.trans
    (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT T.symm (op U) a)

private theorem doubleSection_unitTensor {X : Scheme.{0}} {P : X.Modules}
    (s : 𝟙_ X.Modules ⟶ P) :
    let k := TensorSections.monoidalUnitObjIso X
    let r := k.inv ≫ s
    k.inv ≫ (λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s) =
      (tensorStructureUnitIso (S X)).inv ≫ (r ⊗ₘ r) := by
  let k := TensorSections.monoidalUnitObjIso X
  let r := k.inv ≫ s
  change k.inv ≫ (λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s) =
    ((ρ_ (S X)).inv ≫ (𝟙 (S X) ⊗ₘ k.hom)) ≫ (r ⊗ₘ r)
  rw [Category.assoc,tensorHom_comp_tensorHom,Category.id_comp]
  rw [show k.hom ≫ r = s from k.hom_inv_id_assoc s,rightUnitor_inv_comp_tensorHom]
  dsimp only [r]
  rw [Category.assoc,rightUnitor_inv_naturality_assoc]
  rw [← MonoidalCategory.tensorHom_def]
  have h : (λ_ (𝟙_ X.Modules)) = (ρ_ (𝟙_ X.Modules)) :=
    Iso.ext (unitors_equal (C := X.Modules))
  rw [h]

theorem tensorDoubleWithSection_app {X : Scheme.{0}} {P : X.Modules}
    (s : 𝟙_ X.Modules ⟶ P) (M : X.Modules) (U : X.Opens) (x : Γ(M,U)) :
    let k := TensorSections.monoidalUnitObjIso X
    let a := (k.inv ≫ s).val.app (op U) (1 : Γ(X,U))
    (tensorDoubleWithSection s M).val.app (op U) x =
      TensorSections.tensorSection M (P ⊗ P) U x (TensorSections.tensorSection P P U a a) := by
  let k := TensorSections.monoidalUnitObjIso X
  let r := k.inv ≫ s
  let a := r.val.app (op U) (1 : Γ(X,U))
  let t := (λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s)
  let T := tensorStructureUnitIso M
  have h : tensorDoubleWithSection s M = T.inv ≫ (𝟙 M ⊗ₘ (k.inv ≫ t)) := by
    rw [tensorDoubleWithSection_right]
    change (ρ_ M).inv ≫ (M ◁ t) =
      ((ρ_ M).inv ≫ (𝟙 M ⊗ₘ k.hom)) ≫ (𝟙 M ⊗ₘ (k.inv ≫ t))
    rw [Category.assoc,tensorHom_comp_tensorHom,Category.id_comp,k.hom_inv_id_assoc,id_tensorHom]
  have h₀ : (k.inv ≫ t).val.app (op U) (1 : Γ(X,U)) =
      TensorSections.tensorSection P P U a a := by
    change (k.inv ≫ (λ_ (𝟙_ X.Modules)).inv ≫ (s ⊗ₘ s)).val.app (op U) (1 : Γ(X,U)) = _
    rw [doubleSection_unitTensor]
    erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,
      tensorStructureUnitIso_inv_app,TensorFrameSections.tensorSection_map]
  rw [h]
  erw [SheafOfModules.comp_val,PresheafOfModules.comp_app,ModuleCat.comp_apply,
    tensorStructureUnitIso_inv_app,TensorFrameSections.tensorSection_map,h₀]
  rfl

variable (Z : Over complexBase) {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c]
  (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))

private abbrev P₀ := Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev s₀ := dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c)

include hV in
theorem restrictDoubleTensorFrame_comp_regular (M : Z.left.Modules) :
    (Scheme.Modules.restrictFunctor V.ι).map (tensorDoubleWithSection (s₀ Z c) M) ≫
      (restrictDoubleTensorFrame V.ι M (P₀ Z c) (cartierPoleComplementFrameIso Z c V hV hI)).hom =
        𝟙 (M.restrict V.ι) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro B
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let W := V.ι ''ᵁ B.unop
  let e := cartierPoleComplementFrameIso Z c V hV hI
  let E := restrictDoubleTensorFrame V.ι M (P₀ Z c) e
  change E.hom.val.app B ((tensorDoubleWithSection (s₀ Z c) M).val.app (op W) x) = x
  rw [tensorDoubleWithSection_app]
  have h := cartierPoleComplementFrameIso_tautological_app Z c V hV hI B.unop
  exact (restrictDoubleTensorFrame_pure V.ι M (P₀ Z c) e B.unop x _ 1 h).trans (by simp)

#print axioms restrictDoubleTensorFrame_comp_regular

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
