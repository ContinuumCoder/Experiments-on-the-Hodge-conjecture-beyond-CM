import MumfordUpstream.GaussianCompactHilbertAction
import MumfordUpstream.GaussianHilbertSelectedSurfaces
import MumfordUpstream.GaussianHilbertSheetFibreMap
import MumfordUpstream.GaussianOddSurfaceBasis

/-! The two cohomological readouts of a compactified Hilbert surface
family, on the compact total space and on an individual cover sheet. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.FiniteDirectImage
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveFiniteSurfaceLeray
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]} (hg : g ≠ 0)
    {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z₀ : DimensionCycleSupport F₀.F 2}
    (D : GaussianSurfaceMultisection Y F₀ g Z₀)

private abbrev C := D.completion.cover hg
private abbrev ST {S : TopCat.{0}} (t : S) := rationalStalkFunctor t
private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev s (c : ℂ) (hc) := gaussianAnalyticFibreParameter g c hc
private abbrev I (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev T := hilbertMultisectionSource D.hilbertFamily D.component D.multisection (PrimeSpectrum.basicOpen g)

local instance gaussianRealizedSurfacePaths : LocallyPathConnectedSpace (X Y (g := g)) := by
  let : LocallyPathConnectedSpace (schemeComplexPointsFunctor.obj Y.W.toOver) :=
    ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  exact (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.locallyPathConnectedSpace
local instance gaussianRealizedSurfaceContractible : StronglyLocallyContractibleSpace (X Y (g := g)) := by
  let : StronglyLocallyContractibleSpace (schemeComplexPointsFunctor.obj Y.W.toOver) :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  exact (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.stronglyLocallyContractibleSpace
local instance gaussianRealizedSurfaceMetrizable : MetrizableSpace (X Y (g := g)) := by
  let : MetrizableSpace (schemeComplexPointsFunctor.obj Y.W.toOver) :=
    inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
  exact (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.isEmbedding.metrizableSpace

private abbrev J := injectiveResolution (constantRationalSheaf (X Y (g := g)))
private abbrev B₄ (c : ℂ) (hc) (F : GaussianSmoothFibre Y c) :=
  flatHilbertFibreReadout (f Y (g := g)) (J Y) (s c hc) F.F (gaussianSmoothFibreAnalyticComparison Y g c hc F)

private abbrev SheetReadout {B : CurveCorrespondence D.completion.E Y.W}
    (lift : GaussianCompactHilbertAction Y g hg D.completion B) :=
  ∀ (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ I g)
    (F : GaussianSmoothFibre Y c)
    (z : (C Y hg D).openCurve) (_hz : (C Y hg D).ν z = s c hc)
    (t : schemeComplexPoints (T Y D)) (_ht : schemeComplexPoints.map D.completion.immersion t = z.val)
    (h : schemeComplexPoints.map D.completion.parameter (schemeComplexPoints.map D.completion.immersion t) =
      finiteParameterPoint c),
  ∃ x : (ST (s c hc)).obj (C Y hg D).coefficient,
    B₄ Y c hc F ((ST (s c hc)).map
      (finiteCoverSurfaceCoefficient (C Y hg D).ν
        (finiteCover_isClosedMap (C Y hg D).covering (C Y hg D).finiteFibres) (C Y hg D).finiteFibres lift.action) x) =
    hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
      (Hilbert.Functor.pullbackFamily _
        (gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h)
        D.hilbertFamily.universal)

/-- The readout at every sheet and the action on compact cohomology
come from the same algebraic correspondence. -/
def GaussianHilbertRealizedSurface :=
  Σ Z : CurveCorrespondence D.completion.E Y.W,
    { L : GaussianCompactHilbertAction Y g hg D.completion Z // IsProper Z.second.left ∧ SheetReadout Y hg D L }

namespace GaussianHilbertRealizedSurface

variable {Y hg D} (B : GaussianHilbertRealizedSurface Y hg D)

abbrev correspondence := B.1
abbrev lift := B.2.val
theorem proper : IsProper B.correspondence.second.left := B.2.property.1
theorem sheet : SheetReadout Y hg D B.lift := B.2.property.2

end GaussianHilbertRealizedSurface

theorem GaussianHilbertRealizedSurface.sheet_mem_odd_range
    (B : GaussianHilbertRealizedSurface Y hg D)
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ I g)
    (F : GaussianSmoothFibre Y c)
    (z : (C Y hg D).openCurve) (hz : (C Y hg D).ν z = s c hc)
    (t : schemeComplexPoints (T Y D)) (ht : schemeComplexPoints.map D.completion.immersion t = z.val)
    (h : schemeComplexPoints.map D.completion.parameter (schemeComplexPoints.map D.completion.immersion t) =
      finiteParameterPoint c)
    (e : (ST (s c hc)).obj (gaussianOddCoefficient Y g) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c F)
    (he : ∀ w, e ((ST (s c hc)).map (gaussianCompactFourToOdd Y g) w) =
      gaussianActualFibreOddRestriction Y c F (B₄ Y c hc F w))
    (v : (ST (s c hc)).obj (gaussianOddCoefficient Y g))
    (hv : e v = gaussianActualFibreOddRestriction Y c F
      (hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
        (Hilbert.Functor.pullbackFamily _
          (gaussianHilbertSheetFibreMap D.hilbertFamily D.component D.multisection g D.completion c t h)
          D.hilbertFamily.universal))) :
    v ∈ ((ST (s c hc)).map (gaussianSurfaceOddCoefficient Y g (C Y hg D) B.lift.action)).hom.range := by
  let q : (C Y hg D).coefficient ⟶ flatFamilyR4 (f Y (g := g)) :=
    finiteCoverSurfaceCoefficient (C Y hg D).ν
    (finiteCover_isClosedMap (C Y hg D).covering (C Y hg D).finiteFibres) (C Y hg D).finiteFibres B.lift.action
  have hSheet := B.2.property.2 c hc F z hz t ht h
  obtain ⟨x,hx⟩ := hSheet
  refine ⟨x,e.injective ?_⟩
  change e ((ST (s c hc)).map (q ≫ gaussianCompactFourToOdd Y g) x) = e v
  rw [(ST (s c hc)).map_comp]
  exact (he ((ST (s c hc)).map q x)).trans
    ((congrArg (gaussianActualFibreOddRestriction Y c F) hx).trans hv.symm)

#print axioms GaussianHilbertRealizedSurface.sheet_mem_odd_range

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
