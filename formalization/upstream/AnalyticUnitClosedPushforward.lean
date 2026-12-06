import MumfordUpstream.AnalyticFiniteFreeStalkImage
import MumfordUpstream.NativeHolomorphicExteriorPullback
import OAI.AlgebraicGeometry.Comparison.Betti.ClosedImmersion.Module

/-! A realized algebraic section retains its literal normalization
under the actual analytic closed-immersion pushforward comparison. -/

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
set_option maxHeartbeats 2100000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z

private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z

theorem analyticUnitSectionOn_pushforwardComparison (M : X.left.Modules)
    (V : Opens (schemeComplexPoints Y))
    (a : ((Scheme.Modules.pushforward f.left).obj M).val.obj (op ⊤)) :
    ((moduleAnalytificationPushforwardComparison f).app M).val.app (op V)
        (analyticUnitSectionOn Y V a) =
      analyticUnitSectionOn X (preimageOpen f V)
        (show M.val.obj (op ⊤) from a) := by
  let N := (Scheme.Modules.pushforward f.left).obj M
  let c := (moduleAnalytificationPushforwardComparison f).app M
  let J := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
  let r : op (⊤ : Opens (schemeComplexPoints Y)) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
  let s : op (⊤ : Opens (schemeComplexPoints X)) ⟶ op (preimageOpen f V) :=
    (homOfLE (show preimageOpen f V ≤ ⊤ from le_top)).op
  let aY := ((adj Y).unit.app N).val.app (op ⊤) a
  let aX := ((adj X).unit.app M).val.app (op ⊤) (show M.val.obj (op ⊤) from a)
  have hTop : c.val.app (op ⊤) aY = aX := by
    have h := congrArg (fun k => k.val.app (op ⊤) a)
      (moduleAnalytificationPushforwardComparison_unit f M)
    exact h.trans (moduleAnalytificationPushforwardUnit_sections f M ⊤ a)
  change c.val.app (op V) (((L Y).obj N).val.map r aY) = ((L X).obj M).val.map s aX
  exact (PresheafOfModules.naturality_apply c.val r aY).trans
    (congrArg (((J).obj ((L X).obj M)).val.map r) hTop)

variable [IsClosedImmersion f.left]

theorem analyticUnitSectionOn_closedPushforward (M : X.left.Modules)
    (V : Opens (schemeComplexPoints Y))
    (a : ((Scheme.Modules.pushforward f.left).obj M).val.obj (op ⊤)) :
    ((ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso f).hom.app M).val.app (op V)
        (analyticUnitSectionOn Y V a) =
      analyticUnitSectionOn X (preimageOpen f V)
        (show M.val.obj (op ⊤) from a) :=
  analyticUnitSectionOn_pushforwardComparison f M V a

#print axioms analyticUnitSectionOn_closedPushforward

end
end MumfordUpstream.HolomorphicFreeModuleGenerators
