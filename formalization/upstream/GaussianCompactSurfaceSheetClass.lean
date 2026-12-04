import MumfordUpstream.GaussianCompactSurfaceFibreSheet
import MumfordUpstream.ProjectiveSchemeCycleComparison

/-! The cohomological restriction to an individual analytic sheet is
the restriction of the same relative algebraic cycle. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Polynomial
open Mumford.Betti Mumford.Cubic Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.ProjectiveSchemeCycleComparison
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000

private abbrev P := compactPeriodParameterLine
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pull {X Y : TopCat.{0}} (j : X ⟶ Y) := Functor.singularCohomologyPullback Q j 4

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ P} (D : CompletedHilbertMultisection r a g)
  {R : Variety} (F : R.toOver ⟶ (nativeProduct D.E Y.W).toOver)

private abbrev A := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev Rp := relativeProductOpen D.parameter Y.parameter (A Y g)
private abbrev B := relativeProductOpenInclusion D.parameter Y.parameter (A Y g)
private abbrev X := gaussianPrincipalTotalOpen Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev k := F ≫ nativeProductSnd D.E Y.W
private abbrev W := (Opens.map (pointsMap (k Y g D F))).obj (X Y g)
private abbrev p₀ := inverseImageOpenMap (pointsMap (k Y g D F)) (X Y g)

variable (j : Rp Y g D ⟶ R.toOver)
  (hj : j ≫ F = B Y g D ≫ relativeInclusion D.parameter Y.parameter)
  [IsOpenImmersion j.left] [IsNoetherian R.toOver.left] [MetrizableSpace R.analyticSpace]
  [IsIntegral (Rp Y g D).left] [Smooth (Rp Y g D).hom] [IsNoetherian (Rp Y g D).left]
  [MetrizableSpace (schemeComplexPoints (Rp Y g D))]

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
  (gaussianPrincipalParameterOpen g).opensRange) (M : GaussianSmoothFibre Y c)

private abbrev t := gaussianAnalyticFibreParameter g c hc
private abbrev β := gaussianSmoothFibreAnalyticComparison Y g c hc M
private abbrev ν := (D.cover hg).ν

variable (e : fiberSpace (ν g hg D) (t g c hc))

private abbrev v := gaussianRelativeProductSheet Y g c hc M D.parameter e.val.val
  (congrArg Subtype.val e.property)
private abbrev ι := gaussianCompactSurfaceFibreSheet Y g hg D F j hj c hc M e ≫
  fiberInclusion (p₀ Y g D F ≫ f Y g) (t g c hc)
private abbrev η : TopCat.of M.F.analyticSpace ≅ fiberSpace (f Y g) (t g c hc) :=
  TopCat.isoOfHomeo (β Y g c hc M)

/-- The compact class restricted to the analytic sheet agrees with the
cohomological pullback of the exact relative surface cycle on that sheet. -/
theorem gaussianCompactSurfaceSheet_class (n : ℕ)
    (hn : n + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension R.toOver.hom)
    (z : RationalDimensionCycle R 2) (w : SchemeDimensionCyclePoint (Rp Y g D).hom n →₀ ℚ)
    (hw : openOverGradedRestriction j n (projectiveToSchemeSurfaceCycle R n hn z) = w) :
    pull (η Y g c hc M).hom
      (pull (ι Y g hg D F j hj c hc M e) (pull (W Y g D F).inclusion' (R.rationalCycleClass 2 z))) =
      Betti.Scheme.schemeBettiMap Q 4 (v Y g hg D c hc M e)
        (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (Rp Y g D) n 2
          (GradedOpenClass.BundleCycles.openOverGraded_codimension j n 2 hn) w) := by
  let K := R.rationalCycleClass 2 z
  let i := ι Y g hg D F j hj c hc M e
  let W₀ := (W Y g D F).inclusion'
  let a₀ := (η Y g c hc M).hom
  let v₀ := v Y g hg D c hc M e
  have hOpen := surfaceCycleClass_openRestriction R n j hn z
  rw [hw] at hOpen
  have hMap : a₀ ≫ i ≫ W₀ = schemeComplexPointsFunctor.map v₀ ≫ schemeComplexPointsFunctor.map j := by
    rw [← Functor.map_comp, Category.assoc]
    exact gaussianCompactSurfaceFibreSheet_inclusion Y g hg D F j hj c hc M e
  have hf : pull W₀ ≫ pull i ≫ pull a₀ =
      pull (schemeComplexPointsFunctor.map j) ≫ pull (schemeComplexPointsFunctor.map v₀) := by
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp, Category.assoc,hMap,
      Functor.singularCohomologyPullback_comp]
  rw [hOpen]
  exact ConcreteCategory.congr_hom hf K

#print axioms gaussianCompactSurfaceSheet_class

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
