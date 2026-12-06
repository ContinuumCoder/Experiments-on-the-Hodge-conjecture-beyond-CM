import MumfordUpstream.GaussianSurfaceCoversFromHilbert

/-! The compact multisection of a Hilbert component with a specified
integral surface in its fibre. -/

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

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
