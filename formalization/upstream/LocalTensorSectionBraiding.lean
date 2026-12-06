import OAI.AlgebraicGeometry.SheafCohomology.Projective.LocalTensorSectionCoherence
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PowerCancellationPairing

/-! The braiding of sheaves of modules interchanges their literal pure
tensor sections over every open. -/

namespace MumfordUpstream.LocalTensorSectionBraiding

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

private abbrev F (X : Scheme.{0}) := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
private abbrev W (X : Scheme.{0}) := OfModulesMonoidal.PresheafOfModules.sheafificationW (𝟙 X.ringCatSheaf.obj)

local instance moduleMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance sheafMonoidal (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance moduleSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X
local instance sheafSymmetric (X : Scheme.{0}) : SymmetricCategory (SheafOfModules X.ringCatSheaf) :=
  Monoidal.Scheme.Modules.symmetricCategory X
local instance sheafificationLocalization (X : Scheme.{0}) : (F X).IsLocalization (W X) := by
  change (PresheafOfModules.sheafification
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsLocalization
    (OfModulesMonoidal.PresheafOfModules.sheafificationW
      (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
        X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj))
  infer_instance
local instance sheafificationMonoidalW (X : Scheme.{0}) : (W X).IsMonoidal := by
  change (OfModulesMonoidal.PresheafOfModules.sheafificationW
    (𝟙 (⟨X.sheaf.obj ⋙ forget₂ CommRingCat RingCat,
      X.ringCatSheaf.property⟩ : TopCat.Sheaf RingCat X).obj)).IsMonoidal
  infer_instance

private theorem sheafBraiding_comparison {X : Scheme.{0}} (M N : X.Modules) :
    (β_ M N).hom ≫ (TensorSections.monoidalTensorObjIso N M).hom =
      (TensorSections.monoidalTensorObjIso M N).hom ≫ (F X).map (β_ M.val N.val).hom := by
  let e := (Invertible.Scheme.Modules.sheafifyValIso M).inv
  let f := (Invertible.Scheme.Modules.sheafifyValIso N).inv
  let L := Localization.Monoidal.toMonoidalCategory (L := F X) (W := W X) (Iso.refl _)
  have h₀ : (β_ M N).hom ≫ (f ⊗ₘ e) = (e ⊗ₘ f) ≫ (β_ (L.obj M.val) (L.obj N.val)).hom :=
    (BraidedCategory.braiding_naturality e f).symm
  have h₁ : Functor.LaxMonoidal.μ L M.val N.val ≫ L.map (β_ M.val N.val).hom =
      (β_ (L.obj M.val) (L.obj N.val)).hom ≫ Functor.LaxMonoidal.μ L N.val M.val :=
    Functor.LaxBraided.braided (F := L) M.val N.val
  change (β_ M N).hom ≫ (f ⊗ₘ e) ≫ Functor.LaxMonoidal.μ L N.val M.val =
    ((e ⊗ₘ f) ≫ Functor.LaxMonoidal.μ L M.val N.val) ≫ L.map (β_ M.val N.val).hom
  rw [← Category.assoc, h₀, Category.assoc, ← h₁, Category.assoc]

private theorem tensorSection_inExplicitTensor {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (v : Γ(M,U)) (w : Γ(N,U)) :
    (TensorSections.monoidalTensorObjIso M N).hom.val.app (op U)
      (TensorSections.tensorSection M N U v w) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (M.val ⊗ N.val)).app (op U) (v ⊗ₜ w) := by
  exact SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT
    (TensorSections.monoidalTensorObjIso M N) (op U) _

theorem braiding_tensorSection {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens)
    (v : Γ(M,U)) (w : Γ(N,U)) :
    (β_ M N).hom.val.app (op U) (TensorSections.tensorSection M N U v w) =
      TensorSections.tensorSection N M U w v := by
  let e := TensorSections.monoidalTensorObjIso N M
  let eval := SheafOfModules.evaluation.{0} X.ringCatSheaf (op U)
  apply (eval.mapIso e).toLinearEquiv.injective
  change e.hom.val.app (op U) ((β_ M N).hom.val.app (op U)
    (TensorSections.tensorSection M N U v w)) =
      e.hom.val.app (op U) (TensorSections.tensorSection N M U w v)
  have hc := congrArg (fun a => a.val.app (op U) (TensorSections.tensorSection M N U v w))
    (sheafBraiding_comparison M N)
  change _ = ((F X).map (β_ M.val N.val).hom).val.app (op U)
    ((TensorSections.monoidalTensorObjIso M N).hom.val.app (op U)
      (TensorSections.tensorSection M N U v w)) at hc
  refine hc.trans ?_
  change _ = (TensorSections.monoidalTensorObjIso N M).hom.val.app (op U)
    (TensorSections.tensorSection N M U w v)
  rw [tensorSection_inExplicitTensor, tensorSection_inExplicitTensor]
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  exact (congrArg (fun a => a.app (op U) (v ⊗ₜ w)) (adj.unit.naturality (β_ M.val N.val).hom)).symm

#print axioms braiding_tensorSection

theorem leftUnitor_tensorSection {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (v : Γ(M,U)) :
    (λ_ M).hom.val.app (op U)
        (TensorSections.tensorSection (𝟙_ X.Modules) M U
          (PowerCancellationPairing.localMonoidalUnitSection X U) v) = v := by
  let L := Localization.Monoidal.toMonoidalCategory (L := F X) (W := W X) (Iso.refl _)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let e := Invertible.Scheme.Modules.sheafifyValIso M
  let P : X.PresheafOfModules := 𝟙_ X.PresheafOfModules
  let u₀ : P.obj (op U) := (1 : Γ(X,U))
  let u : Γ(𝟙_ X.Modules,U) := PowerCancellationPairing.localMonoidalUnitSection X U
  let v' : Γ(L.obj M.val,U) := e.inv.val.app (op U) v
  have hu : u = (adj.unit.app P).app (op U) u₀ := by
    let eu := TensorSections.monoidalUnitObjIso X
    let ev := SheafOfModules.evaluation.{0} X.ringCatSheaf (op U)
    apply (ev.mapIso eu).toLinearEquiv.injective
    change eu.hom.val.app (op U) (eu.inv.val.app (op U) u₀) =
      eu.hom.val.app (op U) ((adj.unit.app P).app (op U) u₀)
    exact (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT eu (op U) u₀).trans
      (TensorFrameSections.sheafifyValIso_hom_unit_apply (Invertible.Scheme.Modules.unitObj X) U u₀).symm
  have hv' : v' = (adj.unit.app M.val).app (op U) v := by
    let ev := SheafOfModules.evaluation.{0} X.ringCatSheaf (op U)
    apply (ev.mapIso e).toLinearEquiv.injective
    exact (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT e (op U) v).trans
      (TensorFrameSections.sheafifyValIso_hom_unit_apply M U v).symm
  have hL : (λ_ (L.obj M.val)).hom = Functor.LaxMonoidal.μ L P M.val ≫ L.map (λ_ M.val).hom := by
    have h := Functor.LaxMonoidal.left_unitality L M.val
    change (λ_ (L.obj M.val)).hom = (𝟙 (𝟙_ X.Modules)) ▷ L.obj M.val ≫
      Functor.LaxMonoidal.μ L P M.val ≫ L.map (λ_ M.val).hom at h
    simpa only [id_whiskerRight, Category.id_comp] using h
  have hMul := SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT
    (Localization.Monoidal.μ (F X) (W X) (Iso.refl _) P M.val) (op U)
    ((adj.unit.app (P ⊗ M.val)).app (op U) (u₀ ⊗ₜ v))
  change (Functor.LaxMonoidal.μ L P M.val).val.app (op U)
    ((Functor.OplaxMonoidal.δ L P M.val).val.app (op U)
      ((adj.unit.app (P ⊗ M.val)).app (op U) (u₀ ⊗ₜ v))) = _ at hMul
  have hDelta : (Functor.OplaxMonoidal.δ L P M.val).val.app (op U)
      ((adj.unit.app (P ⊗ M.val)).app (op U) (u₀ ⊗ₜ v)) =
      TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U u v' := by
    exact (TensorSections.sheafification_δ_unit_tmul_eq_tensorSection P M.val U u₀ v).trans
      (congrArg₂ (TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U) hu.symm hv'.symm)
  have hMul' := (congrArg ((Functor.LaxMonoidal.μ L P M.val).val.app (op U)) hDelta).symm.trans hMul
  have hMap := congrArg (fun a => a.val.app (op U)
    (TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U u v')) hL
  change _ = (L.map (λ_ M.val).hom).val.app (op U)
    ((Functor.LaxMonoidal.μ L P M.val).val.app (op U)
      (TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U u v')) at hMap
  rw [hMul'] at hMap
  have hunit := congrArg (fun a => a.app (op U) (u₀ ⊗ₜ v)) (adj.unit.naturality (λ_ M.val).hom)
  change (adj.unit.app M.val).app (op U) ((λ_ M.val).hom.app (op U) (u₀ ⊗ₜ v)) =
    (L.map (λ_ M.val).hom).val.app (op U) ((adj.unit.app (P ⊗ M.val)).app (op U) (u₀ ⊗ₜ v)) at hunit
  have hOne : (λ_ M.val).hom.app (op U) (u₀ ⊗ₜ v) = v := by
    change (1 : Γ(X,U)) • v = v
    exact one_smul _ v
  have hVal : (λ_ (L.obj M.val)).hom.val.app (op U)
      (TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U u v') = v' :=
    hMap.trans (hunit.symm.trans ((congrArg ((adj.unit.app M.val).app (op U)) hOne).trans hv'.symm))
  have hNat := congrArg (fun a => a.val.app (op U)
    (TensorSections.tensorSection (𝟙_ X.Modules) M U u v)) (leftUnitor_naturality e.inv)
  change _ = e.inv.val.app (op U) ((λ_ M).hom.val.app (op U)
    (TensorSections.tensorSection (𝟙_ X.Modules) M U u v)) at hNat
  rw [← id_tensorHom] at hNat
  change (λ_ (L.obj M.val)).hom.val.app (op U)
    ((𝟙 (𝟙_ X.Modules) ⊗ₘ e.inv).val.app (op U) (TensorSections.tensorSection (𝟙_ X.Modules) M U u v)) = _ at hNat
  rw [TensorFrameSections.tensorSection_map] at hNat
  change (λ_ (L.obj M.val)).hom.val.app (op U)
    (TensorSections.tensorSection (𝟙_ X.Modules) (L.obj M.val) U u v') = _ at hNat
  let eval := SheafOfModules.evaluation.{0} X.ringCatSheaf (op U)
  exact (eval.mapIso e.symm).toLinearEquiv.injective (hNat.symm.trans hVal)

theorem rightUnitor_tensorSection {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (v : Γ(M,U)) :
    (ρ_ M).hom.val.app (op U)
        (TensorSections.tensorSection M (𝟙_ X.Modules) U v
          (PowerCancellationPairing.localMonoidalUnitSection X U)) = v := by
  have h := congrArg (fun f => f.val.app (op U)
    (TensorSections.tensorSection M (𝟙_ X.Modules) U v
      (PowerCancellationPairing.localMonoidalUnitSection X U))) (braiding_leftUnitor M)
  change (λ_ M).hom.val.app (op U) ((β_ M (𝟙_ X.Modules)).hom.val.app (op U) _) = _ at h
  rw [braiding_tensorSection,leftUnitor_tensorSection] at h
  exact h.symm

#print axioms leftUnitor_tensorSection
#print axioms rightUnitor_tensorSection

end
end MumfordUpstream.LocalTensorSectionBraiding
