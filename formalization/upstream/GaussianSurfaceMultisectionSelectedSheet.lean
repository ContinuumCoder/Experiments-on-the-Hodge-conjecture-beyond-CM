import MumfordUpstream.GaussianHilbertSelectedPoint
import MumfordUpstream.GaussianSurfaceMultisection

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g Z)

private abbrev U := hilbertMultisectionSource M.hilbertFamily M.component M.multisection (PrimeSpectrum.basicOpen g)

theorem GaussianSurfaceMultisection.exists_selectedSheet
    (hg : g ≠ 0) (c : ℂ)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (z : (M.completion.cover hg).openCurve) (hz : (M.completion.cover hg).ν z = gaussianAnalyticFibreParameter g c hc) :
    ∃ t : schemeComplexPoints (U Y M), schemeComplexPoints.map M.completion.immersion t = z.val ∧
      schemeComplexPoints.map M.completion.parameter (schemeComplexPoints.map M.completion.immersion t) =
        finiteParameterPoint c :=
  @exists_hilbertSelectedSheet (gaussianFiniteFamily Y) M.1 (gaussianFiniteFamilyProjectivePresentation Y)
    M.hilbertFamily M.component M.multisection g M.completion hg c hc z hz

#print axioms GaussianSurfaceMultisection.exists_selectedSheet

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
