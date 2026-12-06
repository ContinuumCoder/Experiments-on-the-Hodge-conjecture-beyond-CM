import MumfordUpstream.ProjectiveKahlerLeftCodifferential
import MumfordUpstream.ProjectiveNativeHarmonicPurity
import OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge

/-! On the chosen smooth projective embedding, left multiplication by the
Fubini–Study form takes harmonic forms to harmonic forms. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ClosedManifoldWedge.Constructions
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
set_option maxRecDepth 3100
set_option maxHeartbeats 2100000

theorem fubiniStudyLeftWedge_closed (X : Variety) (n : ℕ)
    (a : ProjectiveForms X n) (ha : SmoothManifoldForm.d a = 0) :
    SmoothManifoldForm.d (fubiniStudyLeftWedge X a) = 0 := by
  have castClosed {j k : ℕ} (h : j=k) (b : ProjectiveForms X j) (hb : SmoothManifoldForm.d b = 0) :
      SmoothManifoldForm.d (cast (congrArg (ProjectiveForms X) h) b) = 0 := by
    subst k
    exact hb
  exact castClosed (Nat.add_comm 2 n) _
    (manifoldWedge_d_eq_zero _ _ (fubiniStudyClosedForm X).property ha)

theorem fubiniStudyLeftWedge_harmonic (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (n : ℕ) (a : ProjectiveForms X (n+1)) (ha : projectivePositiveLaplacian X n a = 0) :
    projectivePositiveLaplacian X (n+2) (fubiniStudyLeftWedge X a) = 0 := by
  obtain ⟨hd,hδ⟩ := (projectivePositiveLaplacian_eq_zero_iff X n a).mp ha
  apply (projectivePositiveLaplacian_eq_zero_iff X (n+2) (fubiniStudyLeftWedge X a)).mpr
  refine ⟨fubiniStudyLeftWedge_closed X (n+1) a hd,?_⟩
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hz : z ∈ varietyEuclideanDomain X e := chartCoordinateForward_mem X e x hx
  have ht := twistedExteriorDerivative_eq_zero_of_native_harmonic X n e he a ha hz
  have hw := projectiveCodifferential_fubiniStudyLeftWedge_chart X e he n a hz
  rw [hδ,ht] at hw
  have h0 (k : ℕ) : euclideanChartForm X e k 0 z = 0 := by ext v; rfl
  rw [show (0 : ProjectiveForms X n).val = 0 from rfl,h0,covectorWedge_zero_right,sub_zero] at hw
  have hz' : covectorDegreeCast (Nat.add_comm 2 n)
      (0 : OAI.Analysis.DifferentialForms.Manifold.Basic.FormValue (varietyEuclideanModel X) (2+n)) =
      0 := by
    ext v
    simp [covectorDegreeCast_apply]
  rw [hz'] at hw
  apply euclideanChartCoefficients_eq_at X e he (n+2) _ _ x hx
  exact congrArg (exteriorCoordinateEquiv (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis (n+2))
    (hw.trans (h0 (n+2)).symm)

#print axioms fubiniStudyLeftWedge_closed
#print axioms fubiniStudyLeftWedge_harmonic

end
end Mumford.Betti
