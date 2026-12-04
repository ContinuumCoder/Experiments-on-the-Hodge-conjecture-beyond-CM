import MumfordUpstream.GaussianAffineFamilyPoints

/-! The classifying point of a Hilbert multisection defines a
relative point over the actual affine Gaussian parameter. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev A := Spec (.of ℂ[X])

variable {X : Over A} {P : Polynomial ℚ} {B : Has.Core.ProjectivePresentation X}
  (H : ProjectiveHilbertFamily B P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev V : A.Opens := PrimeSpectrum.basicOpen g
private abbrev U := hilbertMultisectionSource H G R (V g)
private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)

def gaussianHilbertSheetFibreMap
    (D : CompletedHilbertMultisection (ν H G R g) (k g) g) (c : ℂ)
    (t : schemeComplexPoints (U H G R g))
    (hs : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c) :
    Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter :=
  Over.homMk (hilbertMultisectionClassifyingPoint H G R g t).left (by
    let : IsOpenImmersion finiteParameterChartOver.left :=
      OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
    apply (cancel_mono finiteParameterChartOver.left).mp
    have h := congrArg Over.Hom.left
      ((hilbertMultisectionClassifyingPoint_parameter H G R g D t).trans hs)
    change ((hilbertMultisectionClassifyingPoint H G R g t).left ≫ H.parameter.hom) ≫
      finiteParameterChartOver.left = (finiteParameterPoint c).left at h
    exact h.trans (gaussianFiniteFamilyPoint_over c).symm)

theorem gaussianHilbertSheetFibreMap_left
    (D : CompletedHilbertMultisection (ν H G R g) (k g) g) (c : ℂ)
    (t : schemeComplexPoints (U H G R g))
    (hs : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c) :
    (gaussianHilbertSheetFibreMap H G R g D c t hs).left =
      (hilbertMultisectionClassifyingPoint H G R g t).left := rfl

#print axioms gaussianHilbertSheetFibreMap

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
