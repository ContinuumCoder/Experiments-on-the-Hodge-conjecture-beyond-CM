import MumfordUpstream.OrdinaryAnalyticAdditiveNaturality
import MumfordUpstream.ExteriorStructureTransportFixedSource
import MumfordUpstream.AlgebraicExteriorPushforwardComposition

/-! The ordinary analytic direct-image coefficient for a morphism of
schemes over the complex numbers respects algebraic composition and
transport of the target's structure morphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AnalyticPoleComplementMap MumfordUpstream.TopologicalCochainPushforward
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000

private abbrev B := AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
private abbrev F (Z : Over complexBase) := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev a (Z : Over complexBase) := Analytification.Base.analytificationMap Z
private abbrev g {X Y : Over complexBase} (f : X ⟶ Y) := f.left.base
private abbrev e (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel X) (schemeComplexPoints X) q

variable {X Y Z : Over complexBase} [IsIntegral X.left] [Smooth X.hom]

def ordinaryAnalyticDirectCoefficient (f : X ⟶ Y) (q : ℕ) :=
  (F Y).map (exteriorModuleSheafToPushforward f q ≫
    (Scheme.Modules.pushforward f.left).map (ordinaryAnalyticFormUnit X q)) ≫
    (P (a X ≫ g f)).map (e X q).hom

def ordinaryAnalyticExteriorUnit (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  (F X).map (ordinaryAnalyticFormUnit X q) ≫ (P (a X)).map (e X q).hom

theorem ordinaryAnalyticDirectCoefficient_from_unit (f : X ⟶ Y) (q : ℕ) :
    (F Y).map (exteriorModuleSheafToPushforward f q) ≫
      (P (g f)).map (ordinaryAnalyticExteriorUnit X q) ≫
      (additivePushforwardComposition (a X) (g f)).hom.app _ =
    ordinaryAnalyticDirectCoefficient f q := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem ordinaryAnalyticDirectCoefficient_comp (f : X ⟶ Y) (j : Y ⟶ Z) (q : ℕ) :
    (F Z).map (exteriorModuleSheafToPushforward j q) ≫ (P (g j)).map (ordinaryAnalyticDirectCoefficient f q) ≫
      (additivePushforwardComposition (a X ≫ g f) (g j)).hom.app _ =
    ordinaryAnalyticDirectCoefficient (f ≫ j) q := by
  let H := F Z
  let J := Scheme.Modules.pushforward j.left
  let u := ordinaryAnalyticFormUnit X q
  let c := exteriorModuleSheafToPushforward j q
  let d := exteriorModuleSheafToPushforward f q
  let e₀ : J.obj ((Scheme.Modules.pushforward f.left).obj (exteriorModuleSheaf X q)) ≅
      (Scheme.Modules.pushforward (f ≫ j).left).obj (exteriorModuleSheaf X q) :=
    (Scheme.Modules.pushforwardComp f.left j.left).app (exteriorModuleSheaf X q)
  let v := (e X q).hom
  let j₀ := g j
  let f₀ := a X ≫ g f
  let c₀ := additivePushforwardComposition f₀ j₀
  let E := Scheme.Modules.pushforwardComp f.left j.left
  have hnorm : c ≫ J.map (d ≫ (Scheme.Modules.pushforward f.left).map u) ≫ E.hom.app _ =
      exteriorModuleSheafToPushforward (f ≫ j) q ≫ (Scheme.Modules.pushforward (f ≫ j).left).map u := by
    rw [J.map_comp,Category.assoc]
    have hNat := E.hom.naturality u
    change J.map ((Scheme.Modules.pushforward f.left).map u) ≫ E.hom.app _ =
      e₀.hom ≫ (Scheme.Modules.pushforward (f ≫ j).left).map u at hNat
    rw [hNat,← Category.assoc (J.map d),← Category.assoc c]
    exact congrArg (· ≫ (Scheme.Modules.pushforward (f ≫ j).left).map u)
      (exteriorModuleSheafToPushforward_comp f j q)
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  have hh := congrArg (fun m => (H.map m).hom.app V x) hnorm
  exact congrArg (fun y => ((P (f₀ ≫ j₀)).map v).hom.app V y) hh

#print axioms ordinaryAnalyticDirectCoefficient_comp
#print axioms ordinaryAnalyticDirectCoefficient_from_unit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
