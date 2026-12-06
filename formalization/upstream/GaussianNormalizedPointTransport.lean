import MumfordUpstream.GaussianNormalizedTransportAtTwoHilbertPoints
import MumfordUpstream.NormalizedGaussianSheetPoint
import MumfordUpstream.GaussianHilbertAnchorClass
import MumfordUpstream.GaussianFiniteParameterMembership
import MumfordUpstream.GaussianSmoothGeometricIntegral
import MumfordUpstream.GaussianHilbertSheetFibreMap

/-! Parallel transport of the original surface class to a prescribed
sheet, using the Betti class on the normalized multisection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.PointedFiniteCurveNormalization
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private abbrev A := gaussianAffineParameterLine
private abbrev V (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g Z)

private abbrev W := gaussianPrincipalTotalSpace Y d
private abbrev f := gaussianPrincipalRestrictedMap Y d
private abbrev U := hilbertMultisectionSource M.hilbertFamily M.component M.multisection
  (PrimeSpectrum.basicOpen g)

theorem exists_gaussianNormalizedPointTransport
    [LocallyPathConnectedSpace (W Y (d := d))] [StronglyLocallyContractibleSpace (W Y (d := d))]
    [MetrizableSpace (W Y (d := d))]
    (J : InjectiveResolution (constantRationalSheaf (W Y (d := d))))
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y (d := d)))) (hτ : IsLocalSectionTransport τ)
    (degree : ClassicalProjectiveHilbertDimension)
    (hW : Y.W.complexDimension = 5)
    (hSmooth : Smooth (Y.parameter.left ∣_ V d))
    (hInt : GaussianIntegralPrincipalFibres Y d)
    (hChart : ContractibleProductChartBasis (f Y (d := d)))
    (hProducts : HasBasePreservingProductCharts (f Y (d := d)))
    (hAnchor : GaussianSurfaceMultisectionRetainsAnchor Y M)
    (hdg : d ∣ g)
    (c₁ : ℂ) (hc₀ : d.eval c₀ ≠ 0)
    (hc₁ : schemeComplexPoints.underlying (finiteParameterPoint c₁) ∈ V g)
    (F₁ : GaussianSmoothFibre Y c₁)
    (t : schemeComplexPoints (U Y M))
    (h : schemeComplexPoints.map M.completion.parameter (schemeComplexPoints.map M.completion.immersion t) =
      finiteParameterPoint c₁) :
    let b₀ := gaussianPrincipalFinitePoint_underlying_mem d c₀ hc₀
    let b₁ := gaussianPrincipalParameterOpen_le_of_dvd hdg hc₁
    let x₀ := gaussianAnalyticFibreParameter d c₀ b₀
    let x₁ := gaussianAnalyticFibreParameter d c₁ b₁
    ∀ w : directImageStalk (f Y (d := d)) 4 x₀,
      flatHilbertFibreReadout (f Y (d := d)) J x₀ F₀.F (gaussianSmoothFibreAnalyticComparison Y d c₀ b₀ F₀) w =
        F₀.F.rationalCycleClass 2 (Finsupp.single Z 1) →
      ∃ r : Path.Homotopic.Quotient x₀ x₁,
        flatHilbertFibreReadout (f Y (d := d)) J x₁ F₁.F (gaussianSmoothFibreAnalyticComparison Y d c₁ b₁ F₁)
          (τ.along r w) =
          hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c₁) F₁.hilbertFibreIso F₁.dimension
            (Hilbert.Functor.pullbackFamily _ (gaussianHilbertSheetFibreMap M.hilbertFamily M.component
              M.multisection g M.completion c₁ t h) M.hilbertFamily.universal) := by
  intro b₀ b₁ x₀ x₁ w hw
  have hc₁' := gaussianEval_ne_zero_of_finitePoint_mem d c₁ b₁
  obtain ⟨s₀,hs₀⟩ := exists_normalizedGaussianAnchorPoint Y M d hAnchor hc₀
  obtain ⟨s₁,hs₁⟩ := exists_normalizedGaussianSheetPoint Y M d hAnchor c₁ hc₁' t h
  let e := gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c₁ t h
  have hA := gaussianHilbertAnchorClass F₀ Z M.hilbertFamily M.point M.fibre
  obtain ⟨hη,hFin,_,_⟩ := hAnchor
  obtain ⟨r,hr⟩ := gaussianNormalizedTransportAtTwoHilbertPoints Y M J
    τ hτ degree hW hSmooth hInt hChart hProducts hη hFin c₁ b₀ b₁ F₁ s₀ s₁ M.point e hs₀ hs₁
    w (hw.trans hA.symm)
  exact ⟨r,hr⟩

#print axioms exists_gaussianNormalizedPointTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
