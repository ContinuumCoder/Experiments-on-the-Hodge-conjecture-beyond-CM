import MumfordUpstream.CurveHardLefschetzFourfoldProof

/-! The square of the Fubini–Study wedge is injective on actual
degree-two forms of a smooth projective fourfold. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerFormParallel.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.VarietyMetric.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanMetricDerivative.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

def fubiniStudyWedgeSquare (X : Variety)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 2) :
    SmoothManifoldForm X.analyticModel X.analyticSpace 6 :=
  manifoldWedge (fubiniStudyClosedForm X).val (manifoldWedge (fubiniStudyClosedForm X).val a)

theorem fubiniStudyWedgeSquare_zero_imp_zero (X : Variety) (hX : X.complexDimension = 4)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 2)
    (ha : fubiniStudyWedgeSquare X a = 0) : a = 0 := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hz : z ∈ varietyEuclideanDomain X e := chartCoordinateForward_mem X e x hx
  let E := varietyEuclideanModel X
  let B := (stdOrthonormalBasis ℝ E).toBasis
  let g := varietyEuclideanMetric X e z
  let kform := euclideanChartForm X e 2 (fubiniStudyClosedForm X).val.val z
  have hReal (v : Fin 2 → E) : (kform v).im = 0 :=
    varietyFubiniStudyForm_real_inChart X e he hz (fun i => varietyEuclideanCoordinates X (v i))
  have hSkew (u v : E) : g (Complex.I • u) v = -g u (Complex.I • v) :=
    projectiveEuclideanMetric_J_skew X e he hz u v
  have hk (u v : E) : realTwoFormContraction kform u v = g (Complex.I • u) v := by
    rw [realTwoFormContraction_eval, real_twoForm_metric_recover kform u v (hReal _), hSkew]
    rfl
  have hE : Module.finrank ℝ E = 8 := by
    rw [((varietyEuclideanCoordinates X).toLinearEquiv.restrictScalars ℝ).finrank_eq]
    change Module.finrank ℝ (Fin X.complexDimension → ℂ) = 8
    simp [Module.finrank_pi_fintype, hX, Complex.finrank_real_complex]
  have hCard : Fintype.card (Fin (Module.finrank ℝ E)) = 8 := (Fintype.card_fin _).trans hE
  let w := manifoldWedge (fubiniStudyClosedForm X).val a
  have hOne := congrFun (projectiveEuclideanChartForm_wedge X e (fubiniStudyClosedForm X).val a) z
  have hTwo := congrFun (projectiveEuclideanChartForm_wedge X e (fubiniStudyClosedForm X).val w) z
  have hZero (n : ℕ) : euclideanChartForm X e n 0 z = 0 := by ext v; rfl
  have hw (u : FormValue E 2) : metricLefschetzWedge B kform 2 u = covectorWedge kform u := by
    rw [metricLefschetzWedge_apply, ← wedge_realTwoForm_eq_doubleSymbol B kform 2 u hReal]
    rfl
  have hw' (u : FormValue E 4) : metricLefschetzWedge B kform 4 u = covectorWedge kform u := by
    rw [metricLefschetzWedge_apply, ← wedge_realTwoForm_eq_doubleSymbol B kform 4 u hReal]
    rfl
  have hOne' : metricLefschetzWedge B kform 2 (euclideanChartForm X e 2 a.val z) =
      euclideanChartForm X e 4 w.val z := (hw _).trans hOne.symm
  have hTwo' : metricLefschetzWedge B kform 4 (euclideanChartForm X e 4 w.val z) = 0 := by
    rw [hw', ← hTwo]
    change euclideanChartForm X e 6 (fubiniStudyWedgeSquare X a).val z = 0
    rw [ha]
    exact hZero 6
  have hInj := metricLefschetzWedge_square_degreeTwo_injective B g
    (varietyEuclideanMetric_positive X e he hz) (varietyEuclideanMetric_symmetric X e he hz)
    hSkew kform hk hCard
  have hc : euclideanChartForm X e 2 a.val z = 0 := hInj (by
    simp only [ContinuousLinearMap.comp_apply,hOne',hTwo',map_zero])
  apply euclideanChartCoefficients_eq_at X e he 2 _ _ x hx
  exact congrArg (exteriorCoordinateEquiv B 2) (hc.trans (hZero 2).symm)

#print axioms fubiniStudyWedgeSquare_zero_imp_zero

end
end Mumford.Betti
