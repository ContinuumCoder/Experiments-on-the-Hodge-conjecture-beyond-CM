import MumfordUpstream.ProjectiveAnalyticConnected
import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective

/-! The top power of the actual Fubini–Study Betti class is nonzero.
This follows directly from its metric coframe and its canonical
Betti functional. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry OAI.Analysis
open OAI.AlgebraicGeometry.ComplexMultiplication
open HodgeComparison.KahlerProjective.CM.Construction HodgeComparison.OrthonormalKahlerForm.CM.Construction
open HodgeComparison.CovectorProduct.CM.Construction HodgeComparison.Powers.CM.Construction
open HodgeComparison.KahlerCohomologyFunctional.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition
open scoped Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The canonical rational top Kähler power is nonzero in the genuine
Betti cohomology of a positive-dimensional projective variety. -/
theorem fubiniStudyPowerQ_top_ne_zero (W : Variety) (k : ℕ)
    (hk : k + 1 = W.complexDimension) : fubiniStudyPowerQ W (k + 1) ≠ 0 := by
  let _ := integralProjective_analyticPathConnected W
  let x : W.analyticSpace := Classical.arbitrary _
  let e := chartAt W.analyticModel x
  let y := e x
  have he : e ∈ atlas W.analyticModel W.analyticSpace := chart_mem_atlas _ _
  have hy : y ∈ e.target := e.map_source (mem_chart_source _ _)
  have hdim : k + 1 = Module.finrank ℂ W.analyticModel := by rw [W.analyticModel_complex_finrank]; exact hk
  let b := projectiveMetricTopBasis W e he y hy k hdim
  let a := fubiniStudyPower W (k + 1)
  have hA : a.val ≠ 0 := by
    intro h
    have hC := metricCoordinateForm_fubiniStudyPower W e he y hy (k + 1)
    have hForm : projectiveMetricKahlerCovector W e he y hy = coframeKahlerForm b.toBasis :=
      real_metric_twoForm_eq_coframe b _
        (projectiveMetricKahlerCovector_real W e he y hy)
        (projectiveMetricKahlerCovector_metric W e he y hy)
    change ProjectiveFormMetric.Constructions.metricCoordinateForm W e he y hy
      ((k + 1) + (k + 1)) (a.val.val.inChart e y) = _ at hC
    rw [h, hForm] at hC
    obtain ⟨c,hc,hR⟩ := coframeKahlerForm_top_positive_multiple b.toBasis
    rw [hR] at hC
    have hzero : ProjectiveFormMetric.Constructions.metricCoordinateForm W e he y hy
        ((k + 1) + (k + 1)) ((0 : DifferentialForms.Manifold.Algebra.SmoothManifoldForm
          W.analyticModel W.analyticSpace ((k + 1) + (k + 1))).val.inChart e y) = 0 := by
      ext v
      rfl
    exact (smul_ne_zero hc.ne' (basisRankOneProduct_ne_zero b.toBasis)) (hC.symm.trans hzero)
  intro h
  have hp := fubiniStudyBettiFunctional_formClass W k a
  change fubiniStudyBettiFunctional W k ((W.deRhamBettiIso ((k + 1) + (k + 1))).hom
    (W.deRhamClass ((k + 1) + (k + 1)) (fubiniStudyPower W (k + 1)))) = _ at hp
  rw [fubiniStudyPower_comparison, h, map_zero, map_zero] at hp
  apply hA
  let _ : MeasurableSpace W.analyticSpace := borel _
  let _ : BorelSpace W.analyticSpace := ⟨rfl⟩
  apply AdjointAlgebra.Constructions.projectiveL2Pair_self_re_nonpos W _ a.val
  rw [← hp]
  simp

#print axioms fubiniStudyPowerQ_top_ne_zero

end

end Mumford.Betti

