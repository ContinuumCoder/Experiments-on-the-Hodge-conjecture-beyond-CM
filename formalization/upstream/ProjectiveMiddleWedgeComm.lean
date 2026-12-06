import MumfordUpstream.CurveLefschetzCovariantWedge
import MumfordUpstream.WedgeFiveTwoComm
import OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful

/-! Left and right exterior multiplication agree in degrees two and five. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ManifoldWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

theorem manifoldWedge_five_two_comm (X : Variety)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 5)
    (b : SmoothManifoldForm X.analyticModel X.analyticSpace 2) :
    manifoldWedge a b = manifoldWedge b a := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hl := congrFun (projectiveEuclideanChartForm_wedge X e a b) z
  have hr := congrFun (projectiveEuclideanChartForm_wedge X e b a) z
  have h := hl.trans ((covectorWedge_five_two_comm _ _).trans hr.symm)
  apply euclideanChartCoefficients_eq_at X e he 7 _ _ x hx
  exact congrArg (exteriorCoordinateEquiv (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis 7) h

#print axioms manifoldWedge_five_two_comm

end
end Mumford.Betti
