import MumfordUpstream.AnalytifiedExteriorPullback
import MumfordUpstream.AnalyticPoleComplementMap

/-! The analytic realization of an algebraic form map into a pushforward
uses the same analytification mate as native holomorphic pullback. -/

namespace MumfordUpstream.AnalyticPoleComplementMap

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Pushforward
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y) (q : ℕ)

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev R (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleDirectImage Z
private abbrev adj (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleAnalytificationAdjunction Z
private abbrev K (Z : Over complexBase) := exteriorModuleSheaf Z q
private abbrev I := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  Analytification.Term.analytifiedExteriorHolomorphicIso Z q

theorem analyticPoleComplementMap_eq_analytification_mate (M : Y.left.Modules)
    (r : M ⟶ (Scheme.Modules.pushforward f.left).obj (K q X)) :
    analyticPoleComplementMap f M q r =
      (L Y).map r ≫ (moduleAnalytificationPushforwardComparison f).app (K q X) ≫ (I f).map (E q X).hom := by
  let N := K q X
  let B := Scheme.Modules.pushforward f.left
  let c := (moduleAnalytificationPushforwardComparison f).app N
  let e := (E q X).hom
  let u := (adj X).unit.app N
  let h := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f
  let z := (R Y).map ((I f).map e)
  have hz : (moduleAnalytificationPushforwardUnit f).app N ≫ z =
      B.map (u ≫ (R X).map e) ≫ h.hom.app (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q) := by
    have hm : (moduleAnalytificationPushforwardUnit f).app N = B.map u ≫ h.hom.app ((L X).obj N) := by
      simp [moduleAnalytificationPushforwardUnit,u,N,B,h]
    have hn : B.map ((R X).map e) ≫ h.hom.app (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q) =
        h.hom.app ((L X).obj N) ≫ z := h.hom.naturality e
    rw [hm,Category.assoc,← hn,Functor.map_comp,Category.assoc]
  apply ((adj Y).homEquiv M _).injective
  rw [(adj Y).homEquiv_unit, (adj Y).homEquiv_unit, analyticPoleComplementMap_normalization]
  rw [Functor.map_comp,Functor.map_comp,← Category.assoc]
  have hn : r ≫ (adj Y).unit.app (B.obj N) = (adj Y).unit.app M ≫ (R Y).map ((L Y).map r) :=
    (adj Y).unit.naturality r
  have hc : (adj Y).unit.app (B.obj N) ≫ (R Y).map c = (moduleAnalytificationPushforwardUnit f).app N :=
    moduleAnalytificationPushforwardComparison_unit f N
  calc
    _ = r ≫ B.map (u ≫ (R X).map e) ≫ h.hom.app (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q) :=
      Category.assoc _ _ _
    _ = r ≫ (moduleAnalytificationPushforwardUnit f).app N ≫ z := congrArg (fun k => r ≫ k) hz.symm
    _ = (r ≫ (adj Y).unit.app (B.obj N)) ≫ (R Y).map c ≫ z := by
      rw [← hc]
      simp only [Category.assoc]
    _ = _ := (congrArg (fun k => k ≫ (R Y).map c ≫ z) hn).trans (Category.assoc _ _ _)

theorem analyticPoleComplementMap_ordinary_pullback :
    analyticPoleComplementMap f (K q Y) q (exteriorModuleSheafToPushforward f q) =
      (E q Y).hom ≫ holomorphicExteriorToPushforward f q :=
  (analyticPoleComplementMap_eq_analytification_mate f q _ _).trans
    (analytifiedExteriorHolomorphicIso_pullback f q).symm

#print axioms analyticPoleComplementMap_ordinary_pullback

end
end MumfordUpstream.AnalyticPoleComplementMap
