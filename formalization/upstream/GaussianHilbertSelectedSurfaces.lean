import MumfordUpstream.GaussianHilbertCoverOpen
import MumfordUpstream.GaussianPrincipalTateHilbert
import MumfordUpstream.GaussianSurfaceCoversFromHilbert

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

def GaussianSurfaceMultisection {c : ℂ} (F : GaussianSmoothFibre Y c)
    (g : ℂ[X]) (Z : DimensionCycleSupport F.F 2) :=
  Σ (P : Polynomial ℚ) (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (G : H.Components) (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))),
    {D : CompletedHilbertMultisection
        (hilbertMultisectionMap H G R (PrimeSpectrum.basicOpen g))
        (hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)) g //
      a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val ∧
      Hilbert.Functor.pullbackFamily _ a H.universal =
        hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.hilbertFibreIso_over Z}

namespace GaussianSurfaceMultisection

variable {Y} {c : ℂ} {F : GaussianSmoothFibre Y c}
    {g : ℂ[X]} {Z : DimensionCycleSupport F.F 2} (D : GaussianSurfaceMultisection Y F g Z)

abbrev hilbertFamily := D.2.1
abbrev point := D.2.2.1
abbrev component := D.2.2.2.1
abbrev multisection := D.2.2.2.2.1
abbrev completion := D.2.2.2.2.2.val
theorem point_mem : D.point.left (⊥ : PrimeSpectrum ℂ) ∈ D.component.val := D.2.2.2.2.2.property.1
theorem fibre : Hilbert.Functor.pullbackFamily _ D.point D.hilbertFamily.universal =
    hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.hilbertFibreIso_over Z :=
  D.2.2.2.2.2.property.2

end GaussianSurfaceMultisection

theorem exists_gaussianCompletedSurfaceBasis (hBasis : GaussianPrincipalSurfaceBasis Y)
    (compactify : CompactifyFiniteEtaleCoverOfLine) :
    ∃ d g : ℂ[X], d ≠ 0 ∧ g ≠ 0 ∧ d ∣ g ∧
      Smooth (Y.parameter.left ∣_ S d) ∧ Smooth (Y.parameter.left ∣_ S g) ∧
      GeometricallyIntegral (Y.parameter.left ∣_ S g) ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y d) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
      ∃ (c : ℂ) (_ : d.eval c ≠ 0) (F : GaussianSmoothFibre Y c)
        (c' : ℂ) (_ : g.eval c' ≠ 0) (_ : GaussianSmoothFibre Y c')
        (n : ℕ) (Z : Fin n → DimensionCycleSupport F.F 2),
        Submodule.span ℚ (Set.range (fun i => gaussianActualFibreOddRestriction Y c F (Z i).rationalCycleClass)) = ⊤ ∧
          ∀ i, Nonempty (GaussianSurfaceMultisection Y F g (Z i)) := by
  obtain ⟨d,hd,_,hSd,hId,hFib,hCd,hMd,c,hc,F,n,Z,_,hSpan,hMult⟩ := hBasis
  obtain ⟨g,hg,hdg,hComplete⟩ := exists_completedGaussianSurfaceMultisections F Z hMult compactify d hd
  obtain ⟨hSg,hIg,hCg,hMg,_,c',hc',⟨F'⟩⟩ :=
    gaussianHilbertCoverOpen_good Y hdg hg hSd hId hFib hCd hMd
  refine ⟨d,g,hd,hg,hdg,hSd,hSg,hIg,hCd,hMd,hCg,hMg,c,hc,F,c',hc',F',n,Z,hSpan,fun i => ?_⟩
  obtain ⟨P,a,C,R,ha,hEq,⟨D⟩⟩ := hComplete i
  exact ⟨⟨P,projectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P,a,C,R,⟨D,ha,hEq⟩⟩⟩

#print axioms exists_gaussianCompletedSurfaceBasis

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
