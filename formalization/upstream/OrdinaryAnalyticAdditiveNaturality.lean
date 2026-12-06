import MumfordUpstream.NativeHolomorphicModuleForgetPullback
import MumfordUpstream.HolomorphicModulePushforwardForgetSquare

/-! Algebraic-to-holomorphic comparison commutes with native pullback
after passing to the underlying additive sheaves. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AnalyticPoleComplementMap MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

private abbrev B := AddCommGrpCat.{0}
private abbrev T (Z : Over complexBase) := TopCat.of (schemeComplexPoints Z)
private abbrev F (Z : Over complexBase) := SheafOfModules.toSheaf Z.left.ringCatSheaf
private abbrev P {T W : TopCat.{0}} (f : T ⟶ W) := TopCat.Sheaf.pushforward B f
private abbrev η (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  ordinaryAnalyticFormUnit Z
private abbrev π (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.holomorphicModuleDirectImage Z
private abbrev Ω (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q
private abbrev U (Z : TopCat.{0}) :=
  sheafCompose (Opens.grothendieckTopology Z) (forget₂ (ModuleCat.{0} ℂ) B)
private abbrev e (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (RegularSmoothness.NativeModel Z) (schemeComplexPoints Z) q

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev a (Z : Over complexBase) := Analytification.Base.analytificationMap Z
private abbrev b := schemeComplexPointsFunctor.map f
private abbrev hf := OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map f ∞
private abbrev Q := Scheme.Modules.pushforward f.left
private abbrev g (q : ℕ) := (holomorphicSheafDirectPullback (schemeComplexPoints.map f) (hf f)).f q
private abbrev h (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  ((F Z).map (η Z q)) ≫ (P (a Z)).map (e Z q).hom

theorem ordinaryAnalyticFormUnit_forget_naturality (q : ℕ) :
    h Y q ≫ (P (a Y)).map ((U (T Y)).map (g f q)) ≫
      (additiveAnalytificationPushforwardSquare f).hom.app
        ((U (T X)).obj ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel X) (T X)).X q)) =
      (F Y).map (MumfordUpstream.AlgebraicExteriorModuleSheaf.exteriorModuleSheafToPushforward f q) ≫
        (P f.left.base).map (h X q) := by
  let E := (e X q).hom
  let H' := SheafOfModules.toSheaf (StructureMorphism.analyticHolomorphicStructureSheaf X)
  let p := holomorphicExteriorToPushforward f q
  let c := additiveAnalytificationPushforwardSquare f
  let s := (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso f).inv.app (Ω X q)
  have h₁ := holomorphicExteriorToPushforward_forget f q
  have h₂ := holomorphicModulePushforwardSquareIso_forget f (Ω X q)
  have h₃ := congrArg (F Y).map (ordinaryAnalyticFormUnit_naturality f q)
  have h₄ := c.hom.naturality E
  change (P (a Y)).map ((P (b f)).map E) ≫
    c.hom.app ((U (T X)).obj ((Holomorphic.SheafComplex.sheafComplex (RegularSmoothness.NativeModel X) (T X)).X q)) =
    c.hom.app (H'.obj (Ω X q)) ≫ (P f.left.base).map ((P (a X)).map E) at h₄
  change ((F Y).map (η Y q) ≫ (P (a Y)).map (e Y q).hom) ≫
    (P (a Y)).map ((U (T Y)).map (g f q)) ≫ _ = _
  simp only [Category.assoc]
  rw [← (P (a Y)).map_comp_assoc, ← h₁, (P (a Y)).map_comp, Category.assoc, h₄, ← h₂]
  change (F Y).map (η Y q) ≫ (F Y).map ((π Y).map p) ≫ (F Y).map s ≫
    (P f.left.base).map ((P (a X)).map E) = _
  have hNat : (F Y).map (η Y q) ≫ (F Y).map ((π Y).map p) ≫ (F Y).map s =
      (F Y).map (MumfordUpstream.AlgebraicExteriorModuleSheaf.exteriorModuleSheafToPushforward f q ≫
        (Q f).map (η X q)) := by
    simp only [← (F Y).map_comp]
    exact h₃
  have hAssoc := congrArg (· ≫ (P f.left.base).map ((P (a X)).map E)) hNat
  rw [← Category.assoc ((F Y).map ((π Y).map p)) ((F Y).map s),← Category.assoc ((F Y).map (η Y q)),hAssoc]
  simp only [h,Functor.map_comp,Category.assoc]
  rfl

#print axioms ordinaryAnalyticFormUnit_forget_naturality

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
