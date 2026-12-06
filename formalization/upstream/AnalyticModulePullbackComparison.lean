import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Analytification commutes with native scheme pullback, with the
canonical mate of the original ringed-space pushforward square. -/

namespace MumfordUpstream.AnalyticModulePullbackComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev O (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf Z
private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z
private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev m := Opens.map (schemeComplexPointsFunctor.map f)

def analyticHolomorphicModulePullback : SheafOfModules.{0} (O Y) ⥤ SheafOfModules.{0} (O X) :=
  SheafOfModules.pullback (F := m f) (ModulePushforwardSquare.analyticHolomorphicStructurePullback f)

def analyticHolomorphicModuleAdjunction : analyticHolomorphicModulePullback f ⊣ J f :=
  @SheafOfModules.pullbackPushforwardAdjunction _ _ _ _ _ _ (m f) _ _
    (ModulePushforwardSquare.holomorphicSchemeMapSite_continuous f)
    (ModulePushforwardSquare.analyticHolomorphicStructurePullback f) _

private abbrev adjAlg := Scheme.Modules.pullbackPushforwardAdjunction f.left

/-- The pullback/analytification exchange, using the original
commutative square of ringed-space maps. -/
def moduleAnalytificationPullbackIso :
    L Y ⋙ analyticHolomorphicModulePullback f ≅ Scheme.Modules.pullback f.left ⋙ L X :=
  Adjunction.leftAdjointUniq
    ((adj Y).comp (analyticHolomorphicModuleAdjunction f))
    (((adjAlg f).comp (adj X)).ofNatIsoRight (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f))

theorem moduleAnalytificationPullbackIso_hom_adjunct (M : Y.left.Modules) :
    (analyticHolomorphicModuleAdjunction f).homEquiv _ _ ((moduleAnalytificationPullbackIso f).hom.app M) =
      (L Y).map ((adjAlg f).unit.app M) ≫
        (moduleAnalytificationPushforwardComparison f).app ((Scheme.Modules.pullback f.left).obj M) := by
  let a := adjAlg f
  let b := adj X
  let c := adj Y
  let d := analyticHolomorphicModuleAdjunction f
  let s := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f
  let e := moduleAnalytificationPullbackIso f
  let M' := (Scheme.Modules.pullback f.left).obj M
  apply (c.homEquiv _ _).injective
  have h₁ := Adjunction.homEquiv_leftAdjointUniq_hom_app (c.comp d) ((a.comp b).ofNatIsoRight s) M
  change c.homEquiv _ _ (d.homEquiv _ _ (e.hom.app M)) = _ at h₁
  refine h₁.trans ?_
  rw [c.homEquiv_naturality_left, c.homEquiv_unit]
  have hc : c.unit.app ((Scheme.Modules.pushforward f.left).obj M') ≫
      (StructureMorphism.holomorphicModuleDirectImage Y).map
        ((moduleAnalytificationPushforwardComparison f).app M') =
      (moduleAnalytificationPushforwardUnit f).app M' :=
    moduleAnalytificationPushforwardComparison_unit f M'
  have ha : ((a.comp b).ofNatIsoRight s).unit.app M =
      a.unit.app M ≫ (Scheme.Modules.pushforward f.left).map (b.unit.app M') ≫
        s.hom.app ((L X).obj M') := Category.assoc _ _ _
  exact ha.trans (congrArg (fun k => a.unit.app M ≫ k) hc.symm)

#print axioms moduleAnalytificationPullbackIso_hom_adjunct

end
end MumfordUpstream.AnalyticModulePullbackComparison
