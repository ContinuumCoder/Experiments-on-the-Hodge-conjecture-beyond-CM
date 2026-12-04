import MumfordUpstream.CurveHilbertFibreClass
import MumfordUpstream.GaussianTateHilbertMultisections

/-! The classifying point of each selected Gaussian surface retains
the surface's ordinary Betti class in the original smooth fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory
open Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem gaussianHilbertAnchorClass {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p}
    {c : ℂ} (F : GaussianSmoothFibre Y c) (Z : DimensionCycleSupport F.F 2)
    {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (ha : Hilbert.Functor.pullbackFamily _ a H.universal =
      hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.hilbertFibreIso_over Z) :
    hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
      (Hilbert.Functor.pullbackFamily _ a H.universal) = F.F.rationalCycleClass 2 (Finsupp.single Z 1) := by
  rw [ha]
  exact hilbertFibreSurfaceClass_ofCycleSupport (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
    F.hilbertFibreIso_over Z

#print axioms gaussianHilbertAnchorClass

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
