import MumfordUpstream.AnalyticPushforwardComposition

/-! Functoriality on the full analytic open, including changes of presentation over ℂ. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]

/-- Pullback on the actual full analytic open. -/
def holomorphicTopPullback (f : X ⟶ Y) (q : ℕ)
    (s : DeRhamComplex.forms (RegularSmoothness.NativeModel Y) (⊤ : Opens (schemeComplexPoints Y)) q) :
    DeRhamComplex.forms (RegularSmoothness.NativeModel X) (⊤ : Opens (schemeComplexPoints X)) q :=
  (holomorphicExteriorToPushforward f q).val.app (op (⊤ : Opens (schemeComplexPoints Y))) s

theorem holomorphicTopPullback_id (q : ℕ)
    (s : DeRhamComplex.forms (RegularSmoothness.NativeModel X) (⊤ : Opens (schemeComplexPoints X)) q) :
    holomorphicTopPullback (𝟙 X) q s = s := by
  rw [holomorphicTopPullback,holomorphicExteriorToPushforward_apply]
  have h : analyticOpenRestriction (𝟙 X) (⊤ : Opens (schemeComplexPoints X)) = id := by
    funext p
    apply Subtype.ext
    exact schemeComplexPoints.map_id p.val
  let U : Opens (schemeComplexPoints X) := ⊤
  have hid (f : U → U)
      (hf : ContMDiff 𝓘(ℂ, RegularSmoothness.NativeModel X) 𝓘(ℂ, RegularSmoothness.NativeModel X) ∞ f)
      (he : f = id) : HolomorphicPullback.pullback f hf q s = s := by
    subst f
    exact HolomorphicPullback.pullback_id q s
  exact hid _ _ h

variable {Z : Over complexBase} [IsIntegral Z.left] [Smooth Z.hom]

theorem holomorphicTopPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℕ)
    (s : DeRhamComplex.forms (RegularSmoothness.NativeModel Z) (⊤ : Opens (schemeComplexPoints Z)) q) :
    holomorphicTopPullback (f ≫ g) q s = holomorphicTopPullback f q (holomorphicTopPullback g q s) :=
  holomorphicExteriorToPushforward_comp_apply f g ⊤ q s

#print axioms holomorphicTopPullback_id
#print axioms holomorphicTopPullback_comp

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
