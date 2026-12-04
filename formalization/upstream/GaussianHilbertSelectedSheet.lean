import MumfordUpstream.GaussianHilbertSelectedSurfaces
import MumfordUpstream.GaussianHilbertCoverSurjectivity

/-! The actual completion of a selected multisection has a sheet over
any point of its principal parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem exists_gaussianSurfaceMultisectionSheet
    {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p} {g : ℂ[X]} (hg : g ≠ 0)
    {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
    (D : GaussianSurfaceMultisection Y F g Z) (s : TopCat.of (gaussianPrincipalAnalyticParameter g)) :
    ∃ z : (D.completion.cover hg).openCurve, (D.completion.cover hg).ν z = s :=
  completedHilbertMultisection_cover_surjective (g := g) D.completion hg s

#print axioms exists_gaussianSurfaceMultisectionSheet

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
