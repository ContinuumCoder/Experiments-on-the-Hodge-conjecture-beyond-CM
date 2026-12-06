import MumfordUpstream.AnalyticUnitClosedPushforward

/-! The analytification unit on an arbitrary Zariski chart and its
literal restriction to a smaller analytic open. -/

namespace MumfordUpstream.HolomorphicFreeModuleGenerators

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z

variable (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom]

/-- The unit section of the actual module analytification on a Zariski
open, restricted to any analytic open contained in it. -/
def analyticUnitOnZariskiOpen {M : Y.left.Modules} (U : Y.left.Opens)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U)
    (a : M.val.obj (op U)) : ((L Y).obj M).val.obj (op V) :=
  ((L Y).obj M).val.map (homOfLE hV).op (((adj Y).unit.app M).val.app (op U) a)

theorem analyticUnitOnZariskiOpen_naturality {M N : Y.left.Modules} (r : M ⟶ N)
    (U : Y.left.Opens) (V : Opens (schemeComplexPoints Y))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U) (a : M.val.obj (op U)) :
    ((L Y).map r).val.app (op V) (analyticUnitOnZariskiOpen Y U V hV a) =
      analyticUnitOnZariskiOpen Y U V hV (r.val.app (op U) a) := by
  let v := ((adj Y).unit.app M).val.app (op U) a
  have h := congrArg (fun f => f.val.app (op U) a) ((adj Y).unit.naturality r)
  exact (PresheafOfModules.naturality_apply ((L Y).map r).val (homOfLE hV).op v).trans
    (congrArg (((L Y).obj N).val.map (homOfLE hV).op) h.symm)

variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] (f : X ⟶ Y)

theorem preimageOpen_le_analyticOpen (U : Y.left.Opens) (V : Opens (schemeComplexPoints Y))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U) :
    preimageOpen f V ≤ Open.AffineIsoEvaluation.analyticOpen X (f.left ⁻¹ᵁ U) := by
  rw [← ModulePushforwardSquare.analyticSchemePreimageOpen_analyticOpen]
  exact fun _ hx => hV hx

theorem analyticUnitOnZariskiOpen_pushforwardComparison (M : X.left.Modules)
    (U : Y.left.Opens) (V : Opens (schemeComplexPoints Y))
    (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U)
    (a : ((Scheme.Modules.pushforward f.left).obj M).val.obj (op U)) :
    ((moduleAnalytificationPushforwardComparison f).app M).val.app (op V)
        (analyticUnitOnZariskiOpen Y U V hV a) =
      analyticUnitOnZariskiOpen X (f.left ⁻¹ᵁ U) (preimageOpen f V)
        (preimageOpen_le_analyticOpen Y f U V hV)
        (show M.val.obj (op (f.left ⁻¹ᵁ U)) from a) := by
  let N := (Scheme.Modules.pushforward f.left).obj M
  let J := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
  let c := (moduleAnalytificationPushforwardComparison f).app M
  let U' := Open.AffineIsoEvaluation.analyticOpen Y U
  let r : op U' ⟶ op V := (homOfLE hV).op
  let aY := ((adj Y).unit.app N).val.app (op U) a
  let aX := ((adj X).unit.app M).val.app (op (f.left ⁻¹ᵁ U)) a
  have hU : c.val.app (op U') aY = aX := by
    have h := congrArg (fun k => k.val.app (op U) a)
      (moduleAnalytificationPushforwardComparison_unit f M)
    exact h.trans (moduleAnalytificationPushforwardUnit_sections f M U a)
  exact (PresheafOfModules.naturality_apply c.val r aY).trans
    (congrArg (((J).obj ((L X).obj M)).val.map r) hU)

#print axioms analyticUnitOnZariskiOpen_naturality
#print axioms analyticUnitOnZariskiOpen_pushforwardComparison

end
end MumfordUpstream.HolomorphicFreeModuleGenerators
