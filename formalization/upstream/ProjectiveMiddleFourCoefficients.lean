import MumfordUpstream.PureClosedTwistedNative
import MumfordUpstream.WedgeFourTwoComm
import MumfordUpstream.ProjectiveMetricWedge
import MumfordUpstream.NativePureHarmonicClass

/-! Kähler wedge and Hodge purity in degree-four metric coordinates. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Conjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Bidegree
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MetricFiber.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000

theorem metricCoordinate_wedge_four_fubiniStudy_zero (X : Variety)
    (a : ProjectiveForms X 4) (hW : manifoldWedge (p := 4) (q := 2) a (fubiniStudyClosedForm X).val = 0)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target) :
    covectorWedge (p := 2) (q := 4) (projectiveMetricKahlerCovector X e he y hy)
      (metricCoordinateForm X e he y hy 4 (a.val.inChart e y)) = 0 := by
  rw [← covectorWedge_four_two_comm (metricCoordinateForm X e he y hy 4 (a.val.inChart e y))]
  have h := congrArg (fun f : ProjectiveForms X 6 =>
    metricCoordinateForm X e he y hy 6 (f.val.inChart e y)) hW
  change metricCoordinateForm X e he y hy (4+2)
      ((rawManifoldWedge (p := 4) (q := 2) a.val (fubiniStudyClosedForm X).val.val).inChart e y) =
    metricCoordinateForm X e he y hy 6 ((0 : RawManifoldForm X.analyticModel X.analyticSpace 6).inChart e y) at h
  rw [rawManifoldWedge_inChart, RawManifoldForm.inChart_zero] at h
  change metricCoordinateForm X e he y hy (4+2)
      (covectorWedge (a.val.inChart e y) ((fubiniStudyClosedForm X).val.val.inChart e y)) =
    metricCoordinateForm X e he y hy 6 0 at h
  rw [metricCoordinateForm_zero, metricCoordinateForm_covectorWedge X e he y hy 4 2] at h
  exact h


#print axioms metricCoordinate_wedge_four_fubiniStudy_zero

end
end Mumford.Betti
