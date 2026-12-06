import MumfordUpstream.GaussianPointedSurfaceMultisections
import MumfordUpstream.GaussianHilbertSheetFibreMap

/-! The original Hilbert classifying points lift to the normalization
of the chosen reduced curve. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Mumford.Betti Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {Z : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g Z) (d : ℂ[X])

private abbrev N := normalizedHilbertSource M.hilbertFamily M.component M.multisection d
private abbrev k := normalizedHilbertClassifyingMap M.hilbertFamily M.component M.multisection d
private abbrev U := hilbertMultisectionSource M.hilbertFamily M.component M.multisection
  (PrimeSpectrum.basicOpen g)

theorem exists_normalizedGaussianAnchorPoint (hA : GaussianSurfaceMultisectionRetainsAnchor Y M)
    (hc : d.eval c₀ ≠ 0) :
    ∃ s : Over.mk (gaussianFiniteFamilyPoint c₀) ⟶ N Y M d, s ≫ k Y M d = M.point := by
  obtain ⟨hη,hFin,x,hx⟩ := hA
  let _ : IsFinite (hilbertCurveMap M.hilbertFamily M.component M.multisection) := hFin
  exact exists_normalizedHilbertPoint M.hilbertFamily M.component M.multisection
    hη d c₀ hc M.point x hx

theorem exists_normalizedGaussianSheetPoint (hA : GaussianSurfaceMultisectionRetainsAnchor Y M)
    (c : ℂ) (hc : d.eval c ≠ 0) (t : schemeComplexPoints (U Y M))
    (ht : schemeComplexPoints.map M.completion.parameter (schemeComplexPoints.map M.completion.immersion t) =
      finiteParameterPoint c) :
    ∃ s : Over.mk (gaussianFiniteFamilyPoint c) ⟶ N Y M d, s ≫ k Y M d =
      gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c t ht := by
  obtain ⟨hη,hFin,_,_⟩ := hA
  let p := hilbertCurveMap M.hilbertFamily M.component M.multisection
  let _ : IsFinite p := hFin
  let a := gaussianHilbertSheetFibreMap M.hilbertFamily M.component M.multisection g M.completion c t ht
  let j := (p ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι
  let y := t.left ≫ j
  have hy : y ≫ hilbertCurveClassifying M.hilbertFamily M.component M.multisection = a.left := by
    rw [gaussianHilbertSheetFibreMap_left]
    change (t.left ≫ j) ≫ (reducedSupportι M.multisection ≫ reducedSupportι _) =
      t.left ≫ (j ≫ reducedSupportι M.multisection) ≫ reducedSupportι _
    simp only [Category.assoc]
  exact exists_normalizedHilbertPoint M.hilbertFamily M.component M.multisection
    hη d c hc a y hy

#print axioms exists_normalizedGaussianAnchorPoint
#print axioms exists_normalizedGaussianSheetPoint

end

end MumfordUpstream.GaussianWeierstrassGraphComparison
