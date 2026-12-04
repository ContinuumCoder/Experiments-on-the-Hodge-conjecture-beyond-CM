import MumfordUpstream.GaussianPrincipalSurfaceCorrections

/-! Carry the corrected compact Gaussian classes through the trace
and obtain curve support for all sixteen marked projected words. -/

namespace Mumford.MumfordSquare

open AlgebraicGeometry CategoryTheory
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

theorem exists_gaussianBranchCorrections_of_realized_surfaces (T : Mumford1969ClassicalTheory)
    (realize : ∀ {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p), Y.W.complexDimension = 5 →
      ∀ {g : ℂ[X]} (hg : g ≠ 0), Smooth (Y.parameter.left ∣_ S g) →
        GeometricallyIntegral (Y.parameter.left ∣_ S g) →
        ∀ {c : ℂ} {F : GaussianSmoothFibre Y c} {Z : DimensionCycleSupport F.F 2}
          (D : GaussianSurfaceMultisection Y F g Z), Nonempty (GaussianHilbertRealizedSurface Y hg D)) :
    ∃ r, GaussianBranchCorrections r := by
  obtain ⟨r,hr⟩ := T.principalSurfaceBasis
  refine ⟨r,fun t hp ht Y hW D => ?_⟩
  exact exists_gaussianMarkedCorrections_of_realized_surfaces Y T hp hW (hr t ht hp Y hW D)
    (fun {g} hg hS hI {c} {F} {Z} M =>
      realize Y hW (g := g) hg hS hI (c := c) (F := F) (Z := Z) M)

#print axioms exists_gaussianBranchCorrections_of_realized_surfaces

end
end Mumford.MumfordSquare
