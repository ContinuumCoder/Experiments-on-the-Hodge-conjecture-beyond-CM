import OAI.AlgebraicGeometry.Comparison.Betti.Module.SheafificationRestriction
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal
import OAI.AlgebraicGeometry.SheafCohomology.Projective.TensorFrameSections
import MumfordUpstream.CubicProjectiveFreeSections
import MumfordUpstream.CubicProjectiveTensorUnit

/-! # Tensor sections and restriction to an open subscheme -/

namespace MumfordUpstream.CubicProjectiveOpenTensorSections

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti.Module
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CubicProjectiveFreeSections CubicProjectiveTensorUnit

noncomputable section

local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]

private abbrev rawRingMap := PullbackTensorMonoidal.Scheme.Modules.restrictRingHom f

private def ringMap : Y.ringCatSheaf ⟶
    (f.opensFunctor.sheafPushforwardContinuous RingCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
  ⟨rawRingMap f⟩

private abbrev sheafify (Z : Scheme.{0}) := PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.obj)

private abbrev sheafifyAdj (Z : Scheme.{0}) := PresheafOfModules.sheafificationAdjunction (𝟙 Z.ringCatSheaf.obj)

private abbrev presheafTensorIso (M N : X.Modules) :=
  PullbackTensorMonoidal.PresheafOfModules.pushforwardTensorIso (rawRingMap f) M.val N.val

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The explicit comparison of the sheaf tensor with open restriction,
formed from the pointwise comparison of tensors and the sheafification unit. -/
def restrictTensorSectionIso (M N : X.Modules) :
    (M ⊗ N).restrict f ≅ M.restrict f ⊗ N.restrict f :=
  (Scheme.Modules.restrictFunctor f).mapIso (TensorSections.monoidalTensorObjIso M N) ≪≫
    (SheafificationRestriction.sheafificationRestrictionIso (ringMap f) (M.val ⊗ N.val)).symm ≪≫
    (sheafify Y).mapIso (presheafTensorIso f M N).symm ≪≫
    (TensorSections.monoidalTensorObjIso (M.restrict f) (N.restrict f)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem restrictionSheafification_unit (P : X.PresheafOfModules) (U : Y.Opens)
    (p : P.obj (op (f ''ᵁ U))) :
    let Q := (PresheafOfModules.pushforward (rawRingMap f)).obj P
    let c := SheafificationRestriction.sheafificationRestrictionIso (ringMap f) P
    c.hom.val.app (op U) (((sheafifyAdj Y).unit.app Q).app (op U) p) =
      ((sheafifyAdj X).unit.app P).app (op (f ''ᵁ U)) p := by
  dsimp only
  let Q := (PresheafOfModules.pushforward (rawRingMap f)).obj P
  let c := SheafificationRestriction.sheafificationRestrictionIso (ringMap f) P
  let adj := sheafifyAdj Y
  have hMap : adj.homEquiv Q _ c.hom = (PresheafOfModules.pushforward (rawRingMap f)).map
      ((sheafifyAdj X).unit.app P) :=
    (PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj)).apply_symm_apply _
  exact congrArg (fun a => a.app (op U) p) ((adj.homEquiv_unit Q _ c.hom).symm.trans hMap)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem restrict_presheaf_tensor_hom (M N : X.Modules) (U : Y.Opens)
    (x : Γ(M, f ''ᵁ U)) (y : Γ(N, f ''ᵁ U)) :
    (presheafTensorIso f M N).hom.app (op U)
        (show ((M.restrict f).val ⊗ (N.restrict f).val).obj (op U) from x ⊗ₜ y) =
      (show (M.val ⊗ N.val).obj (op (f ''ᵁ U)) from x ⊗ₜ y) := by
  let g : Γ(Y, U) →+* Γ(X, f ''ᵁ U) := (f.appIso U).inv.hom
  let hg : Function.Bijective g := ConcreteCategory.bijective_of_isIso (f.appIso U).inv
  exact PullbackTensorMonoidal.ModuleCat.restrictScalarsTensorIso_hom_tmul g hg
    (M.val.obj (op (f ''ᵁ U))) (N.val.obj (op (f ''ᵁ U))) x y

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On pure sections, the explicit restriction comparison is the
identity on the two section representatives. -/
theorem restrictTensorSectionIso_inv_pure (M N : X.Modules) (U : Y.Opens)
    (x : Γ(M, f ''ᵁ U)) (y : Γ(N, f ''ᵁ U)) :
    (restrictTensorSectionIso f M N).inv.val.app (op U)
        (TensorSections.tensorSection (M.restrict f) (N.restrict f) U x y) =
      TensorSections.tensorSection M N (f ''ᵁ U) x y := by
  let P := M.val ⊗ N.val
  let Q := (PresheafOfModules.pushforward (rawRingMap f)).obj P
  let P' := (M.restrict f).val ⊗ (N.restrict f).val
  let q := presheafTensorIso f M N
  let c := SheafificationRestriction.sheafificationRestrictionIso (ringMap f) P
  let e := TensorSections.monoidalTensorObjIso M N
  let e' := TensorSections.monoidalTensorObjIso (M.restrict f) (N.restrict f)
  let u : P'.obj (op U) := x ⊗ₜ y
  let v : P.obj (op (f ''ᵁ U)) := x ⊗ₜ y
  let s := ((sheafifyAdj Y).unit.app P').app (op U) u
  let r := ((sheafifyAdj Y).unit.app Q).app (op U) v
  let p := ((sheafifyAdj X).unit.app P).app (op (f ''ᵁ U)) v
  have h₁ := SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e' (op U) s
  have h₂ := congrArg (fun h => h.app (op U) u) ((sheafifyAdj Y).unit.naturality q.hom).symm
  change ((sheafify Y).map q.hom).val.app (op U) s =
      ((sheafifyAdj Y).unit.app Q).app (op U) (q.hom.app (op U) u) at h₂
  have h₂' : ((sheafify Y).map q.hom).val.app (op U) s = r :=
    h₂.trans (congrArg (((sheafifyAdj Y).unit.app Q).app (op U)) (restrict_presheaf_tensor_hom f M N U x y))
  have h₃ : c.hom.val.app (op U) r = p := restrictionSheafification_unit f P U v
  change e.inv.val.app (op (f ''ᵁ U)) (c.hom.val.app (op U)
    (((sheafify Y).map q.hom).val.app (op U) (e'.hom.val.app (op U) (e'.inv.val.app (op U) s)))) = _
  exact (congrArg (fun z => e.inv.val.app (op (f ''ᵁ U)) (c.hom.val.app (op U)
    (((sheafify Y).map q.hom).val.app (op U) z))) h₁).trans
    ((congrArg (fun z => e.inv.val.app (op (f ''ᵁ U)) (c.hom.val.app (op U) z)) h₂').trans
      (congrArg (fun z => e.inv.val.app (op (f ''ᵁ U)) z) h₃))

set_option backward.isDefEq.respectTransparency false in
/-- A section of the second factor that trivializes its frame induces an
isomorphism of section modules by tensoring with it. -/
theorem tensorSection_bijective_of_frame (M N : X.Modules) (U : Y.Opens)
    (frame : N.restrict f ≅ Invertible.Scheme.Modules.unitObj Y)
    (y : Γ(N, f ''ᵁ U)) (hy : frame.hom.val.app (op U) y = (1 : Γ(Y, U))) :
    Function.Bijective (fun x => TensorSections.tensorSection M N (f ''ᵁ U) x y) := by
  let M' := M.restrict f
  let N' := N.restrict f
  let O := Invertible.Scheme.Modules.unitObj Y
  let E := restrictTensorSectionIso f M N
  let H := (Iso.refl M' ⊗ᵢ frame) ≪≫ tensorStructureUnitIso M'
  let F := sectionEvaluation Y U
  let J : (M ⊗ N).restrict f ≅ M' := E ≪≫ H
  have hf (x : Γ(M, f ''ᵁ U)) : (F.mapIso J).hom
      (TensorSections.tensorSection M N (f ''ᵁ U) x y) = x := by
    let p := TensorSections.tensorSection M N (f ''ᵁ U) x y
    let q := TensorSections.tensorSection M' N' U x y
    have hE : E.hom.val.app (op U) p = q :=
      (congrArg (fun a => E.hom.val.app (op U) a) (restrictTensorSectionIso_inv_pure f M N U x y).symm).trans
        (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E (op U) q)
    have hMap := TensorFrameSections.tensorSection_map (X := Y)
      (𝟙 M') frame.hom U x y
    have h' : (𝟙 M' ⊗ₘ frame.hom).val.app (op U) q =
        TensorSections.tensorSection M' O U x (1 : Γ(Y, U)) := by
      exact hMap.trans (congrArg₂ (TensorSections.tensorSection M' O U) rfl hy)
    let hTot := (tensorStructureUnitIso M').hom.val.app (op U)
    change hTot ((𝟙 M' ⊗ₘ frame.hom).val.app (op U) (E.hom.val.app (op U) p)) = x
    exact (congrArg (fun z => hTot ((𝟙 M' ⊗ₘ frame.hom).val.app (op U) z)) hE).trans
      ((congrArg hTot h').trans (tensorStructureUnitIso_pure_section M' U x))
  have heq : (fun x => TensorSections.tensorSection M N (f ''ᵁ U) x y) = (F.mapIso J).inv := by
    funext x
    apply (ConcreteCategory.bijective_of_isIso (F.mapIso J).hom).1
    exact (hf x).trans (ConcreteCategory.congr_hom (F.mapIso J).inv_hom_id x).symm
  rw [heq]
  exact ConcreteCategory.bijective_of_isIso (F.mapIso J).inv

#print axioms restrictTensorSectionIso_inv_pure
#print axioms tensorSection_bijective_of_frame

end

end MumfordUpstream.CubicProjectiveOpenTensorSections
