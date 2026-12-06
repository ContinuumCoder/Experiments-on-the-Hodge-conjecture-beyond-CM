import MumfordUpstream.AnalyticOpenModuleRestriction

/-! The comparison on an analytic chart carries the original algebraic
unit section to the unit section of its algebraic restriction. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) [IsOpenImmersion f.left]

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z

theorem analytificationRestrictIso_unit (M : Y.left.Modules) :
    (adj Y).unit.app M ≫ (StructureMorphism.holomorphicModuleDirectImage Y).map
      ((analyticOpenModuleRestrictionAdjunction f).homEquiv _ _ ((analytificationRestrictIso f).hom.app M)) =
    (Scheme.Modules.restrictAdjunction f.left).unit.app M ≫
      (moduleAnalytificationPushforwardUnit f).app (M.restrict f.left) := by
  let a := Scheme.Modules.restrictAdjunction f.left
  let b := adj X
  let c := adj Y
  let d := analyticOpenModuleRestrictionAdjunction f
  let s := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f
  let e := analytificationRestrictIso f
  let M' := M.restrict f.left
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (c.comp d) ((a.comp b).ofNatIsoRight s) M
  change c.homEquiv _ _ (d.homEquiv _ _ (e.hom.app M)) = _ at h
  exact ((c.homEquiv_unit _ _ _).symm.trans h).trans (Category.assoc _ _ _)

theorem analytificationRestrictIso_unit_sections (M : Y.left.Modules) (U : Y.left.Opens)
    (m : M.val.obj (op U)) :
    let V := Open.AffineIsoEvaluation.analyticOpen Y U
    let W := (Opens.map (schemeComplexPointsFunctor.map f)).obj V
    let a := ((adj Y).unit.app M).val.app (op U) m
    let b := ((analyticOpenModuleRestrictionAdjunction f).unit.app ((L Y).obj M)).val.app (op V) a
    ((analytificationRestrictIso f).hom.app M).val.app (op W) b =
      ((moduleAnalytificationPushforwardUnit f).app (M.restrict f.left)).val.app (op U)
        (((Scheme.Modules.restrictAdjunction f.left).unit.app M).val.app (op U) m) := by
  intro V W a b
  have h := analytificationRestrictIso_unit f M
  rw [(analyticOpenModuleRestrictionAdjunction f).homEquiv_unit] at h
  exact congrArg (fun k => k.val.app (op U) m) h

#print axioms analytificationRestrictIso_unit_sections

end
end MumfordUpstream.AnalyticOpenModuleRestriction
