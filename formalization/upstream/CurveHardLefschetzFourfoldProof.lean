import MumfordUpstream.CurveLefschetzCodifferentialWedge
import MumfordUpstream.CurveLefschetzHarmonicReduction
import MumfordUpstream.CurveLefschetzMetricCommutator
import MumfordUpstream.CurveLefschetzRotation

/-! Hard Lefschetz from degree three to degree five on a smooth projective
complex fourfold, using the actual Chern class and Betti cup product. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerFormParallel.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.VarietyMetric.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanMetricDerivative.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 2000000

private theorem fubiniStudyWedge_harmonic_coclosed (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace] (a : ProjectiveSmoothHarmonics X 2) :
    projectiveCodifferential X 4 (manifoldWedge (p := 3) (q := 2) a.val (fubiniStudyClosedForm X).val) = 0 := by
  have hL : projectivePositiveLaplacian X 2 a.val = 0 := a.property
  have hδ := ((projectivePositiveLaplacian_eq_zero_iff X 2 a.val).mp hL).2
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hz : z ∈ varietyEuclideanDomain X e := chartCoordinateForward_mem X e x hx
  have ht := twistedExteriorDerivative_eq_zero_of_projective_harmonic X e he a.val hL hz
  have hw := projectiveCodifferential_wedge_fubiniStudy_chart X e he a.val hz
  rw [hδ, ht] at hw
  have h0 (n : ℕ) : euclideanChartForm X e n 0 z = 0 := by ext v; rfl
  rw [show (0 : SmoothManifoldForm X.analyticModel X.analyticSpace 2).val = 0 from rfl, h0,
    covectorWedge_zero_right, sub_zero] at hw
  apply euclideanChartCoefficients_eq_at X e he 4 _ _ x hx
  exact congrArg (exteriorCoordinateEquiv (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis 4)
    (hw.trans (h0 4).symm)

private theorem fubiniStudyWedge_three_zero_imp_zero (X : Variety) (hX : X.complexDimension = 4)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3)
    (ha : manifoldWedge (p := 3) (q := 2) a (fubiniStudyClosedForm X).val = 0) : a = 0 := by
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
  have hw := congrFun (projectiveEuclideanChartForm_wedge X e a (fubiniStudyClosedForm X).val) z
  rw [ha] at hw
  have h0 (n : ℕ) : euclideanChartForm X e n 0 z = 0 := by ext v; rfl
  have ha0 : covectorWedge (p := 2) (q := 3) kform (euclideanChartForm X e 3 a.val z) = 0 := by
    rw [← covectorWedge_three_two_comm]
    exact hw.symm.trans (h0 5)
  have hc := kahlerWedge_degreeThree_zero_imp_zero B g (varietyEuclideanMetric_positive X e he hz)
    (varietyEuclideanMetric_symmetric X e he hz) hSkew kform hReal hk hCard _ ha0
  apply euclideanChartCoefficients_eq_at X e he 3 _ _ x hx
  exact congrArg (exteriorCoordinateEquiv B 3) (hc.trans (h0 3).symm)

theorem hardLefschetzFourfoldDegreeThree : HardLefschetzFourfoldDegreeThree :=
  cupAmple_bijective_of_fubiniStudy_injective
    (fubiniStudyCupInjective_of_harmonicWedge
      (fun X _ _ _ a => fubiniStudyWedge_harmonic_coclosed X a)
      fubiniStudyWedge_three_zero_imp_zero)

#print axioms hardLefschetzFourfoldDegreeThree

end
end Mumford.Betti
