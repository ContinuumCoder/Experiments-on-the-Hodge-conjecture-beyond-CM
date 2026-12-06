import MumfordUpstream.ProjectiveCurvaturePullback
import MumfordUpstream.ProjectiveTopKahlerNonzero
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveNaturality
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! Rational Fubini–Study classes restrict along a projective embedding
and along every closed subvariety given the induced embedding. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveScheme.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.IntrinsicProjectiveCharts.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.ProjectiveCurvaturePullback
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev FCoord (X : Variety) := Fin (X.ambientDimension + 1)

/-- The genuine rational Fubini–Study class pulls back to the class of
the induced projective embedding. -/
theorem fubiniStudyClassQ_pullback (X Y : Variety) (f : X.toOver ⟶ Y.toOver)
    (hι : FCoord X = FCoord Y)
    (h : (hι ▸ projectiveEmbeddingCoordinates X :
      X.analyticSpace → Projectivization ℂ (FCoord Y → ℂ)) =
      projectiveEmbeddingCoordinates Y ∘ schemeComplexPoints.map f) :
    pullback f 2 (fubiniStudyClassQ Y) = fubiniStudyClassQ X := by
  let g := schemeComplexPoints.map f
  let hg := X.real_contMDiff_map f ∞
  let P := ClosedPullback.manifoldClosedFormsPullback g hg 2
  have hForm : P (fubiniStudyClosedForm Y) = fubiniStudyClosedForm X := by
    apply Subtype.ext
    apply Algebra.SmoothManifoldForm.ext
    exact congrFun (projectiveCurvatureForm_pullback_of_indices g hg hι
      (projectiveEmbeddingCoordinates Y) (projectiveEmbeddingCoordinates_continuous Y)
      (projectiveEmbeddingCoordinates_holomorphic Y)
      (projectiveEmbeddingCoordinates X) (projectiveEmbeddingCoordinates_continuous X)
      (projectiveEmbeddingCoordinates_holomorphic X) h)
  apply X.rationalCohomologyInclusion_injective 2
  have hQ := ConcreteCategory.congr_hom (X.rationalCohomologyInclusion_pullback f 2) (fubiniStudyClassQ Y)
  change X.rationalCohomologyInclusion 2 (pullback f 2 (fubiniStudyClassQ Y)) =
    X.complexBettiPullback f 2 (Y.rationalCohomologyInclusion 2 (fubiniStudyClassQ Y)) at hQ
  have hN := ConcreteCategory.congr_hom (X.deRhamBettiIso_naturality f 2)
    (Y.deRhamClass 2 (fubiniStudyClosedForm Y))
  change X.complexBettiPullback f 2 ((Y.deRhamBettiIso 2).hom (Y.deRhamClass 2 (fubiniStudyClosedForm Y))) =
    (X.deRhamBettiIso 2).hom (X.deRhamPullback f 2 (Y.deRhamClass 2 (fubiniStudyClosedForm Y))) at hN
  have hD := ClosedPullback.manifoldDeRhamFormClass_pullback_apply g hg 2 (fubiniStudyClosedForm Y)
  change X.deRhamPullback f 2 (Y.deRhamClass 2 (fubiniStudyClosedForm Y)) =
    X.deRhamClass 2 (P (fubiniStudyClosedForm Y)) at hD
  rw [hQ, ← fubiniStudyClassQ_comparison, hN, hD, hForm, fubiniStudyClassQ_comparison]

private theorem fubiniStudyPowerQ_one (X : Variety) :
    fubiniStudyPowerQ X 1 = fubiniStudyClassQ X := by
  exact cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of X.analyticSpace))
    (fubiniStudyClassQ X)

private theorem fubiniStudyPowerQ_two (X : Variety) :
    fubiniStudyPowerQ X 2 = singularCohomologyCup (TopCat.of X.analyticSpace) 2 2
      (fubiniStudyClassQ X) (fubiniStudyClassQ X) := by
  change singularCohomologyCup (TopCat.of X.analyticSpace) 2 2
    (fubiniStudyPowerQ X 1) (fubiniStudyClassQ X) = _
  rw [fubiniStudyPowerQ_one]

/-- The square of the total Fubini–Study class restricts to the
square of the class for every induced embedding. -/
theorem fubiniStudySquareQ_pullback (X Y : Variety) (f : X.toOver ⟶ Y.toOver)
    (hι : FCoord X = FCoord Y)
    (h : (hι ▸ projectiveEmbeddingCoordinates X :
      X.analyticSpace → Projectivization ℂ (FCoord Y → ℂ)) =
      projectiveEmbeddingCoordinates Y ∘ schemeComplexPoints.map f) :
    pullback f 4 (fubiniStudyPowerQ Y 2) = fubiniStudyPowerQ X 2 := by
  have h1 := fubiniStudyClassQ_pullback X Y f hι h
  rw [fubiniStudyPowerQ_two, fubiniStudyPowerQ_two]
  exact (singularCohomologyCup_pullback (pointsMap f) 2 2 (fubiniStudyClassQ Y) (fubiniStudyClassQ Y)).trans
    (by change singularCohomologyCup (TopCat.of X.analyticSpace) 2 2
          (pullback f 2 (fubiniStudyClassQ Y)) (pullback f 2 (fubiniStudyClassQ Y)) = _
        rw [h1])

#print axioms fubiniStudyClassQ_pullback
#print axioms fubiniStudySquareQ_pullback

end
end Mumford.Betti
