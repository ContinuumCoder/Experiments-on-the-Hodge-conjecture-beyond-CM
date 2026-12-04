import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.RelativeSupportPullback
import MumfordUpstream.BettiPushforwardOpen

/-! The two actual compact algebraic projections induce the same
square on the restricted analytic family and the completed Hilbert cover. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial AlgebraicGeometry
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev P := compactPeriodParameterLine
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ P} (D : CompletedHilbertMultisection r a g)
  {R : Variety} (j : R.toOver ⟶ D.E.toOver) (k : R.toOver ⟶ Y.W.toOver)
  (hk : j ≫ D.parameter = k ≫ Y.parameter)

private abbrev C := D.cover hg
private abbrev X := gaussianPrincipalTotalOpen Y g
private abbrev T := (Opens.map (pointsMap k)).obj (X Y g)
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev q := inverseImageOpenMap (pointsMap k) (X Y g)

include hk in
private theorem leftProjection_mem (x : T Y g k) :
    schemeComplexPoints.map D.parameter (schemeComplexPoints.map j x.val) ∈ gaussianPrincipalAnalyticParameter g := by
  have hx := x.property
  change schemeComplexPoints.map Y.parameter (schemeComplexPoints.map k x.val) ∈ gaussianPrincipalAnalyticParameter g at hx
  rw [← schemeComplexPoints.map_comp, hk, schemeComplexPoints.map_comp]
  exact hx

/-- The projection to the curve uses the same open points as the
finite Hilbert-cover correction. -/
def gaussianCompactSurfaceProjection : TopCat.of (T Y g k) ⟶ (C g hg D).openCurve :=
  TopCat.ofHom ⟨fun x => ⟨schemeComplexPoints.map j x.val,leftProjection_mem Y g D j k hk x⟩,
    ((schemeComplexPoints.continuous_map j).comp continuous_subtype_val).subtype_mk _⟩

theorem gaussianCompactSurfaceProjection_left :
    gaussianCompactSurfaceProjection Y g hg D j k hk ≫ (C g hg D).i =
      (T Y g k).inclusion' ≫ pointsMap j := by
  apply TopCat.ext
  intro x
  rfl

theorem gaussianCompactSurfaceProjection_over :
    gaussianCompactSurfaceProjection Y g hg D j k hk ≫ (C g hg D).ν = q Y g k ≫ f Y g := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change schemeComplexPoints.map D.parameter (schemeComplexPoints.map j x.val) =
    schemeComplexPoints.map Y.parameter (schemeComplexPoints.map k x.val)
  rw [← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,hk]

#print axioms gaussianCompactSurfaceProjection_left
#print axioms gaussianCompactSurfaceProjection_over

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
