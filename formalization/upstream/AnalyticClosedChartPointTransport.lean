import MumfordUpstream.HolomorphicOpenImagePullback
import MumfordUpstream.CartesianHolomorphicPointTransport

/-! Closed-chart form pullback commutes with the restriction of the
image open and with multiplication by a holomorphic function. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev K (B : Opens (schemeComplexPoints Z)) := preimageOpen k B
private abbrev U (B : Opens (schemeComplexPoints Z)) := preimageOpen i ((openImageFunctor f).obj B)
private abbrev F (B : Opens (schemeComplexPoints Z)) (q : ℕ) := analyticClosedChartFormPullback k w f i h B q
private abbrev j (B : Opens (schemeComplexPoints Z)) := analyticCartesianOpenMap k w f i h B
private abbrev J (B : Opens (schemeComplexPoints Z)) := analyticCartesianOpenMap_smooth i k w f h B

theorem analyticClosedChartFormPullback_restrict {B B' : Opens (schemeComplexPoints Z)} (p : B ≤ B') (q : ℕ)
    (a : DeRhamComplex.forms (E X) (U f i B') q) :
    let u : U f i B ≤ U f i B' := ((Opens.map (schemeComplexPointsFunctor.map i)).map ((openImageFunctor f).map (homOfLE p))).le
    let v : K k B ≤ K k B' := ((Opens.map (schemeComplexPointsFunctor.map k)).map (homOfLE p)).le
    F k w f i h B q (HolomorphicPullback.pullback (Opens.inclusion u)
      (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) u) q a) =
    HolomorphicPullback.pullback (Opens.inclusion v)
      (contMDiff_inclusion (I := 𝓘(ℂ,E D)) (n := ∞) v) q (F k w f i h B' q a) := by
  intro u v
  change analyticClosedChartFormPullback k w f i h B q (HolomorphicPullback.pullback (Opens.inclusion u)
      (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) u) q a) =
    HolomorphicPullback.pullback (Opens.inclusion v) (contMDiff_inclusion (I := 𝓘(ℂ,E D)) (n := ∞) v) q
      (analyticClosedChartFormPullback k w f i h B' q a)
  rw [holomorphicClosedChartPullback, holomorphicClosedChartPullback,
    ← HolomorphicPullback.pullback_comp, ← HolomorphicPullback.pullback_comp]
  rfl

theorem analyticClosedChartFormPullback_smul (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (c : C^∞⟮𝓘(ℂ,E X), U f i B; 𝓘(ℂ), ℂ⟯)
    (a : DeRhamComplex.forms (E X) (U f i B) q) :
    F k w f i h B q (c • a) =
      c.comp ⟨j k w f i h B,J k w f i h B⟩ • F k w f i h B q a := by
  change analyticClosedChartFormPullback k w f i h B q (c • a) =
    c.comp (⟨j k w f i h B,J k w f i h B⟩ : C^∞⟮𝓘(ℂ,E D), K k B; 𝓘(ℂ,E X), U f i B⟯) •
      analyticClosedChartFormPullback k w f i h B q a
  rw [holomorphicClosedChartPullback,holomorphicClosedChartPullback]
  exact ManifoldHolomorphicModules.pullback_function_smul (j k w f i h B) (J k w f i h B) q c a

#print axioms analyticClosedChartFormPullback_restrict
#print axioms analyticClosedChartFormPullback_smul

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
