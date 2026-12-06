import MumfordUpstream.GaussianHilbertCoverOpen
import MumfordUpstream.GaussianPrincipalTateHilbert
import MumfordUpstream.GaussianSurfaceMultisection

/-! Simultaneously complete the multisections of a geometric surface
basis and retain the two parameter opens used by their comparisons. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

theorem exists_gaussianCompletedSurfaceBasis (hBasis : GaussianPrincipalSurfaceBasis Y)
    (compactify : CompactifyFiniteEtaleCoverOfLine) :
    ∃ d g : ℂ[X], d ≠ 0 ∧ g ≠ 0 ∧ d ∣ g ∧
      Smooth (Y.parameter.left ∣_ S d) ∧ Smooth (Y.parameter.left ∣_ S g) ∧
      GaussianIntegralPrincipalFibres Y g ∧ GaussianIntegralPrincipalFibres Y d ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y d) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
      Mumford.CurveFiberStalk.HasBasePreservingProductCharts (gaussianPrincipalRestrictedMap Y d) ∧
      ∃ (c : ℂ) (_ : d.eval c ≠ 0) (F : GaussianSmoothFibre Y c)
        (c' : ℂ) (_ : g.eval c' ≠ 0) (_ : GaussianSmoothFibre Y c')
        (n : ℕ) (Z : Fin n → DimensionCycleSupport F.F 2),
        Submodule.span ℚ (Set.range (fun i => gaussianActualFibreOddRestriction Y c F (Z i).rationalCycleClass)) = ⊤ ∧
          ∀ i, ∃ M : GaussianSurfaceMultisection Y F g (Z i), GaussianSurfaceMultisectionRetainsAnchor Y M := by
  obtain ⟨d,hd,_,hSd,hFib,hCd,hMd,hProducts,c,hc,F,n,Z,_,hSpan,hMult⟩ := hBasis
  obtain ⟨g,hg,hdg,hComplete⟩ := exists_completedGaussianPointedSurfaceMultisections F Z hMult compactify d hd
  obtain ⟨hSg,hIg,hCg,hMg,_,c',hc',⟨F'⟩⟩ :=
    gaussianHilbertCoverOpen_good Y hdg hg hSd hFib hCd hMd
  exact ⟨d,g,hd,hg,hdg,hSd,hSg,hIg,gaussianIntegralPrincipalFibres_of_smoothFibreModels Y d hFib,
    hCd,hMd,hCg,hMg,hProducts,c,hc,F,c',hc',F',n,Z,hSpan,hComplete⟩

#print axioms exists_gaussianCompletedSurfaceBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
