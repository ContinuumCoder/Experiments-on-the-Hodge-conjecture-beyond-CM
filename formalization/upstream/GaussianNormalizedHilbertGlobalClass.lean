import MumfordUpstream.GaussianNormalizedHilbertAmbient
import MumfordUpstream.GaussianHilbertDimensionBounds

/-! Both Gaussian Hilbert endpoint classes are restrictions of the
same ordinary Betti class on the normalized multisection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev A := gaussianAffineParameterLine
private abbrev Q := ModuleCat.of ℚ ℚ

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {B₀ : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g B₀) (d : ℂ[X])

abbrev gaussianNormalizedHilbertSource :=
  normalizedHilbertSource M.hilbertFamily M.component M.multisection d

abbrev gaussianNormalizedHilbertBase :=
  hilbertCurveBase A.hom (gaussianNormalizedHilbertSource Y M d)

abbrev gaussianNormalizedHilbertTotal :=
  hilbertCurveTotal A.hom (gaussianFiniteFamily Y) (gaussianNormalizedHilbertSource Y M d)

private abbrev X := gaussianNormalizedHilbertTotal Y M d
private abbrev T := gaussianNormalizedHilbertSource Y M d
private abbrev Z := M.hilbertFamily.universal
private abbrev j := normalizedHilbertClassifyingMap M.hilbertFamily M.component M.multisection d

theorem gaussianNormalizedHilbertGlobalClass_restrict
    [IsIntegral (gaussianNormalizedHilbertBase Y M d).left]
    [Smooth (gaussianNormalizedHilbertBase Y M d).hom]
    [IsNoetherian (gaussianNormalizedHilbertBase Y M d).left]
    [IsIntegral (X Y M d).left] [Smooth (X Y M d).hom] [IsNoetherian (X Y M d).left]
    [MetrizableSpace (schemeComplexPoints (X Y M d))]
    (degree : ClassicalProjectiveHilbertDimension)
    (hBase : TranscendenceDimension.schemeTranscendenceDimension (gaussianNormalizedHilbertBase Y M d).hom = 1)
    (hDim : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (X Y M d).hom)
    (hSmooth : Smooth (hilbertCurveProjection A.hom (gaussianFiniteFamily Y) (T Y M d)).left)
    (c : ℂ) (F : GaussianSmoothFibre Y c)
    (s : Over.mk (gaussianFiniteFamilyPoint c) ⟶ T Y M d)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ M.hilbertFamily.parameter)
    (ha : s ≫ j Y M d = a) :
    Betti.Scheme.schemeBettiMap Q 4
      (hilbertCurveFibreMap A.hom (gaussianAffinePoint c).w s F.F F.hilbertFibreIso F.hilbertFibreIso_over)
        (hilbertCurveGlobalClass A.hom (Z Y M) (j Y M d) hDim) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) F.hilbertFibreIso F.dimension
        (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a (Z Y M)) := by
  have hSupport := hilbertFamilyBaseChange_supportDimensionLE degree
    (Z Y M) M.hilbertFamily.universal_hilbertPolynomial (gaussianFiniteFamilyPoint c) (s ≫ j Y M d)
  rw [gaussianHilbertPolynomial_natDegree Y M degree] at hSupport
  have h := hilbertCurveGlobalClass_restrict A.hom (Z Y M) (j Y M d) hBase hDim hSmooth
    (gaussianAffinePoint c).w s F.F F.hilbertFibreIso F.hilbertFibreIso_over F.dimension hSupport
  rwa [ha] at h

#print axioms gaussianNormalizedHilbertGlobalClass_restrict

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
