import MumfordUpstream.GaussianHilbertDimensionBounds
import MumfordUpstream.GaussianHilbertRelativeProductSheet
import MumfordUpstream.GaussianHilbertSheetFibreMap

/-! The selected algebraic Hilbert sheet satisfies the dimension bound
in the native refined specialization, with its original fibre ideal. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry TopologicalSpace
open Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 40000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀}
    {g : ℂ[X]} {Z₀ : DimensionCycleSupport F₀.F 2} (D : GaussianSurfaceMultisection Y F₀ g Z₀)
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
      (gaussianPrincipalParameterOpen g).opensRange)
    (M : GaussianSmoothFibre Y c)
    (t : schemeComplexPoints (hilbertMultisectionSource D.hilbertFamily D.component D.multisection
      (PrimeSpectrum.basicOpen g)))
    (ht : schemeComplexPoints.map D.completion.parameter (schemeComplexPoints.map D.completion.immersion t) =
      finiteParameterPoint c)

private abbrev v := gaussianRelativeProductSheet Y g c hc M D.completion.parameter
  (schemeComplexPoints.map D.completion.immersion t) ht
private abbrev I := hilbertRelativeIdeal Y D.hilbertFamily D.component D.multisection g D.completion
private abbrev a := gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t ht

/-- The actual scheme-theoretic fibre on the chosen sheet has every
irreducible component of dimension at most two. -/
theorem gaussianHilbertActualSheet_componentDimensionLE (degree : ClassicalProjectiveHilbertDimension)
    (C : irreducibleComponents ((I Y D).comap (v Y D c hc M t ht).left).subscheme) :
    SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm
        (componentPoint M.F.toOver ((I Y D).comap (v Y D c hc M t ht).left) C)) M.F.toOver.hom ≤ 2 := by
  let u := a Y D c t ht
  let j := v Y D c hc M t ht
  have hu : u.left = (hilbertMultisectionClassifyingPoint D.hilbertFamily D.component D.multisection g t).left :=
    gaussianHilbertSheetFibreMap_left D.hilbertFamily D.component D.multisection g D.completion c t ht
  have hI := gaussianHilbertRelativeSheet_ideal Y D.hilbertFamily D.component D.multisection g D.completion
    c hc M t ht u hu
  exact gaussianHilbertRelativeSheet_componentDimensionLE Y D c M u degree j hI C

#print axioms gaussianHilbertActualSheet_componentDimensionLE

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
