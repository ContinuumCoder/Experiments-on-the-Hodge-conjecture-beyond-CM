import MumfordUpstream.GaussianCompactLerayCorrectionsParabolic
import MumfordUpstream.GaussianProjectiveTraceSupport
import MumfordUpstream.GaussianTateHilbertMultisections
import MumfordUpstream.GaussianRestrictedSchemePoints

/-! Apply the compact Leray correction on the actual smooth quotient
using its rational connectedness and the geometric parameter charts. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic Mumford.Betti
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.Coniveau (geometricConiveau)
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveFiniteSurfaceLeray
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev W {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :=
  schemeComplexPointsFunctor.obj Y.W.toOver

local instance gaussianParabolicSurfaceApplicationDerived (X : TopCat.{0}) :
  HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

theorem gaussianMarkedCorrections_of_compactSurfaceActions_and_parabolicReadout
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (g : ℂ[X]) (hg : g ≠ 0)
    (parabolicity : by
      let : StronglyLocallyContractibleSpace (W Y) :=
        ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
      let : LocallyPathConnectedSpace (W Y) :=
        ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
      let : MetrizableSpace (W Y) := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
      exact GaussianCompactParabolicReadout Y g (gaussianCompactResolution Y))
    (moving : GeometricConiveauPullbackInDegreeFive)
    (blochSrinivas : RationalConnectivityConiveauThree)
    (hRC : RationallyConnected Y.W)
    (hW : Y.W.complexDimension = 5)
    (hCompact : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (hMarked : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g))
    (c : ℂ) (hc : g.eval c ≠ 0) (F : GaussianSmoothFibre Y c)
    {I : Type} [Fintype I] (C : I → GaussianSurfaceCover g)
    (u : ∀ i, GaussianSurfaceAction Y g (C i))
    (A : I → Variety) (Z : ∀ i, CurveCorrespondence (A i) Y.W)
    (hProper : ∀ i, IsProper (Z i).second.left)
    (β : ∀ i, (C i).cohomology →ₗ[ℚ] (A i).rationalCohomology 1)
    (hAction : by
      let : StronglyLocallyContractibleSpace (W Y) :=
        ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
      let : LocallyPathConnectedSpace (W Y) :=
        ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
      let : MetrizableSpace (W Y) := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
      exact ∀ (i : I) (z : (C i).cohomology), surfaceCoverAction Y g (C i) (u i) z =
        surfaceCorrespondenceAction Y g (gaussianCompactResolution Y) (A i) (Z i) (β i z))
    (split : hasCoefficientSplit Y g C u) :
    GaussianMarkedRestrictionCorrections Y g := by
  let : StronglyLocallyContractibleSpace (W Y) :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let : LocallyPathConnectedSpace (W Y) :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let : MetrizableSpace (W Y) := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
  let T := gaussianPrincipalTotalSpace Y g
  let : StronglyLocallyContractibleSpace T := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
  let : LocallyPathConnectedSpace T := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
  let : MetrizableSpace T := (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace
  let J₀ := injectiveResolution (constantRationalSheaf T)
  let s := finiteParameterPoint c
  have hPt : s ∈ gaussianPrincipalAnalyticParameter g := by
    change s ∈ Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver g))
    rw [gaussianPrincipalParameterOpenOver_pointRange]
    exact ⟨c,hc,rfl⟩
  have hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange := by
    rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen] at hPt
    exact hPt
  let e : F.F.toOver ≅ actualComplexFibre Y.parameter s := Over.isoMk F.iso F.above
  exact exists_gaussianCompactCorrections_of_surfaceActions_and_parabolicReadout Y g (gaussianCompactResolution Y) J₀
    parabolicity moving hW hg hCompact s hs F.F F.dimension e
    (blochSrinivas Y.W hRC) (gaussianMarkedAffineFirstStep_isIso Y g hg hMarked) C u A Z hProper β hAction split

#print axioms gaussianMarkedCorrections_of_compactSurfaceActions_and_parabolicReadout

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
