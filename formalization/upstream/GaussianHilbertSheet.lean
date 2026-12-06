import MumfordUpstream.HilbertComponentPaths
import MumfordUpstream.GaussianSurfaceCoversFromHilbert
import MumfordUpstream.ComplexPointPullback
import MumfordUpstream.GaussianRestrictedSchemePoints

/-! Every analytic sheet of a completed Hilbert cover comes from the
original algebraic multisection and hence from its chosen Hilbert
component. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits Set Polynomial TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev S := affineSchemeOver ℂ ℂ[X]
private abbrev A := Spec (.of ℂ[X])

variable {X : Over A} {P : Polynomial ℚ} {B : Has.Core.ProjectivePresentation X}
  (H : ProjectiveHilbertFamily B P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev V : A.Opens := PrimeSpectrum.basicOpen g
private abbrev U := hilbertMultisectionSource H G R (V g)
private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)

theorem hilbertCoverBaseInclusion_pointRange : range (schemeComplexPoints.map (k g)) =
    (gaussianPrincipalAnalyticParameter g : Set (schemeComplexPoints compactPeriodParameterLine)) := by
  rw [schemeComplexPoints.range_map_of_isOpenImmersion,gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen]
  change schemeComplexPoints.underlying ⁻¹' range (k g).left =
    schemeComplexPoints.underlying ⁻¹' ((gaussianPrincipalParameterOpen g).opensRange : Set _)
  rw [← Scheme.Hom.coe_opensRange,hilbertCoverBaseInclusion_principalRange]

/-- An analytic sheet of the finite compactification over the selected
principal open lifts to a literal point of the original multisection. -/
theorem exists_hilbertMultisectionPoint_of_principal
    (D : CompletedHilbertMultisection (ν H G R g) (k g) g) (s : schemeComplexPoints D.E.toOver)
    (hs : schemeComplexPoints.map D.parameter s ∈ gaussianPrincipalAnalyticParameter g) :
    ∃ t : schemeComplexPoints (U H G R g), schemeComplexPoints.map D.immersion t = s := by
  have h := complexPoint_range_eq_preimage_of_pullback (ν H G R g) D.immersion (k g) D.parameter D.paramPullback
  rw [hilbertCoverBaseInclusion_pointRange] at h
  have ht : s ∈ range (schemeComplexPoints.map D.immersion) := h.symm ▸ hs
  exact ht

def hilbertMultisectionComponentOverComplex :
    U H G R g ⟶ H.componentOverComplex (S := S) G :=
  Over.homMk (hilbertMultisectionToComponent H G R (V g)).left (by
    have h := (hilbertMultisectionToComponent H G R (V g)).w
    change (hilbertMultisectionToComponent H G R (V g)).left ≫ H.componentMap G =
      (ν H G R g).left ≫ (V g).ι at h
    have h' := congrArg (fun k : (U H G R g).left ⟶ A => k ≫ S.hom) h
    change (hilbertMultisectionToComponent H G R (V g)).left ≫ (H.componentMap G ≫ S.hom) =
      (ν H G R g).left ≫ (V g).ι ≫ finiteParameterChartOver.left ≫ compactPeriodParameterLine.hom
    simpa only [Category.assoc,finiteParameterChartOver.w] using h')

abbrev hilbertMultisectionClassifyingPoint (t : schemeComplexPoints (U H G R g)) :
    schemeComplexPoints (H.parameterOverComplex (S := S)) :=
  schemeComplexPoints.map
    (hilbertMultisectionComponentOverComplex H G R g ≫ H.componentInclusion (S := S) G) t

theorem hilbertMultisectionClassifyingPoint_mem (t : schemeComplexPoints (U H G R g)) :
    schemeComplexPoints.underlying (hilbertMultisectionClassifyingPoint H G R g t) ∈ G.val := by
  have h := H.componentInclusion_pointRange (S := S) G
  apply h.le
  exact ⟨schemeComplexPoints.map (hilbertMultisectionComponentOverComplex H G R g) t,
    (schemeComplexPoints.map_comp _ _ _).symm⟩

theorem hilbertMultisectionClassifyingPoint_parameter
    (D : CompletedHilbertMultisection (ν H G R g) (k g) g) (t : schemeComplexPoints (U H G R g)) :
    schemeComplexPoints.map finiteParameterChartOver
      (schemeComplexPoints.map (H.parameterToBase (S := S)) (hilbertMultisectionClassifyingPoint H G R g t)) =
    schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) := by
  let a := (hilbertMultisectionToComponent H G R (V g)).left
  have h₀ := (hilbertMultisectionToComponent H G R (V g)).w
  have h₁ : a ≫ H.componentMap G = (ν H G R g).left ≫ (V g).ι := h₀
  have h₂ : a ≫ reducedSupportι (H.componentSupport G) ≫ H.parameter.hom ≫ finiteParameterChartOver.left =
      (ν H G R g).left ≫ (k g).left := by
    have h := congrArg (fun j : (U H G R g).left ⟶ A => j ≫ finiteParameterChartOver.left) h₁
    change a ≫ reducedSupportι (H.componentSupport G) ≫ H.parameter.hom ≫ finiteParameterChartOver.left =
      (ν H G R g).left ≫ (V g).ι ≫ finiteParameterChartOver.left
    simpa only [ProjectiveHilbertFamily.componentMap,Category.assoc] using h
  have hD : D.immersion.left ≫ D.parameter.left = (ν H G R g).left ≫ (k g).left :=
    congrArg Over.Hom.left D.paramCommutes
  apply Over.OverMorphism.ext
  have h := congrArg (fun j : (U H G R g).left ⟶ compactPeriodParameterLine.left => t.left ≫ j)
    (h₂.trans hD.symm)
  change t.left ≫ (a ≫ reducedSupportι (H.componentSupport G)) ≫ H.parameter.hom ≫ finiteParameterChartOver.left =
    t.left ≫ D.immersion.left ≫ D.parameter.left
  simpa only [Category.assoc] using h

#print axioms exists_hilbertMultisectionPoint_of_principal
#print axioms hilbertMultisectionClassifyingPoint_mem
#print axioms hilbertMultisectionClassifyingPoint_parameter

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
