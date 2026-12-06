import MumfordUpstream.AnalyticUnitClosedPushforward
import MumfordUpstream.TopologicalCochainPushforward

/-! The underlying additive sheaf unit is compatible with the actual
analytification isomorphism for a closed immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.TopologicalCochainPushforward
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
private abbrev F (X : Over complexBase) := SheafOfModules.toSheaf X.left.ringCatSheaf
private abbrev A (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction X
private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev G (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf X)
private abbrev a (X : Over complexBase) := Analytification.Base.analytificationMap X

variable {D X : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
  [IsIntegral X.left] [Smooth X.hom] (i : D ⟶ X) [IsClosedImmersion i.left]

private abbrev j := schemeComplexPointsFunctor.map i
private abbrev e := Analytification.Base.analytificationMap_naturality i
private abbrev z := ClosedImmersion.Module.moduleAnalytificationClosedPushforwardIso i
private abbrev K (M : D.left.Modules) := (G D).obj ((L D).obj M)
private abbrev S := Scheme.Modules.pushforward i.left

theorem analyticClosedPushforwardUnderlyingUnit (M : D.left.Modules) :
    (F X).map ((A X).unit.app ((S i).obj M)) ≫
      (P (a X)).map ((G X).map ((z i).hom.app M)) ≫
      (additivePushforwardComposition (j i) (a X) ≪≫
        eqToIso (congrArg (fun f => P f) (e i))).hom.app (K M) =
    (F X).map ((S i).map ((A D).unit.app M)) ≫
      (additivePushforwardComposition (a D) i.left.base).hom.app (K M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro m
  let W := U.unop
  let b := (z i).hom.app M
  let H := StructureMorphism.holomorphicModuleDirectImage X
  have hu := congrArg (fun t => t.val.app (op W) m) (moduleAnalytificationPushforwardComparison_unit i M)
  have hs := moduleAnalytificationPushforwardUnit_sections i M W m
  change (((A X).unit.app ((S i).obj M) ≫ H.map b).val.app (op W)) m =
    ((A D).unit.app M).val.app (op (i.left ⁻¹ᵁ W)) m
  exact hu.trans hs

#print axioms analyticClosedPushforwardUnderlyingUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
