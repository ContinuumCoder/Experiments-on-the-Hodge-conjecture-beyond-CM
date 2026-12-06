import MumfordUpstream.ProjectiveL2PointwiseDetection
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective

/-! A closed form positive relative to the actual Kähler top form
is detected by its Betti class. -/

namespace Mumford.Betti

open CategoryTheory MeasureTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerProjective.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.ExteriorPair.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Form.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4700
set_option maxHeartbeats 2400000

theorem projectiveKahlerTop_strict_positive_ray (X : IntegralProjectiveVariety)
    (k : ℕ) (hdim : k+1 = Module.finrank ℂ X.analyticModel)
    (m : ℕ) (a : SmoothManifoldForm X.analyticModel X.analyticSpace m)
    (t : manifoldClosedForms X.analyticModel X.analyticSpace ((k+1)+(k+1)))
    (ha : a ≠ 0)
    (h : ∀ x : X.analyticSpace, let e := chartAt X.analyticModel x
      let he := chart_mem_atlas X.analyticModel x
      let hy := e.map_source (mem_chart_source X.analyticModel x)
      ∃ r : ℝ, 0 ≤ r ∧
        metricCoordinateForm X e he (e x) hy ((k+1)+(k+1)) (t.val.val.inChart e (e x)) =
        r • metricCoordinateForm X e he (e x) hy ((k+1)+(k+1))
          ((fubiniStudyPower X (k+1)).val.val.inChart e (e x)) ∧
        (r = 0 → a.val x = 0)) :
    0 < (fubiniStudyBettiFunctional X k ((X.deRhamBettiIso ((k+1)+(k+1))).hom
      (X.deRhamClass ((k+1)+(k+1)) t))).re := by
  let _ : MeasurableSpace X.analyticSpace := borel _
  let _ : BorelSpace X.analyticSpace := ⟨rfl⟩
  let n := (k+1)+(k+1)
  let ω := (fubiniStudyPower X (k+1)).val
  have hpos (x : X.analyticSpace) :
      0 ≤ (projectiveFormPointPair X n ω.val t.val.val x).re ∧
        ((projectiveFormPointPair X n ω.val t.val.val x).re = 0 → a.val x = 0) := by
    let e := chartAt X.analyticModel x
    let he := chart_mem_atlas X.analyticModel x
    let hy := e.map_source (mem_chart_source X.analyticModel x)
    let w := metricCoordinateForm X e he (e x) hy n (ω.val.inChart e (e x))
    have hw : w ≠ 0 := by
      have hf := metricCoordinateForm_fubiniStudyPower X e he (e x) hy (k+1)
      let b := projectiveMetricTopBasis X e he (e x) hy k hdim
      have hκ := real_metric_twoForm_eq_coframe b _
        (projectiveMetricKahlerCovector_real X e he (e x) hy)
        (projectiveMetricKahlerCovector_metric X e he (e x) hy)
      obtain ⟨d, hd, hPower⟩ := coframeKahlerForm_top_positive_multiple b.toBasis
      change w = _ at hf
      rw [hκ, hPower] at hf
      rw [hf]
      exact smul_ne_zero hd.ne' (basisRankOneProduct_ne_zero b.toBasis)
    obtain ⟨r, hr, hrt, hz⟩ := h x
    have hread : (projectiveFormPointPair X n ω.val t.val.val x).re =
        r * (formMetricPair n w w).re := by
      change (formMetricPair n w
        (metricCoordinateForm X e he (e x) hy n (t.val.val.inChart e (e x)))).re = _
      have hpair := formMetricPair_real_smul n w w (1 : ℝ) r
      rw [one_smul, one_mul] at hpair
      rw [hrt, hpair]
      simp [Complex.mul_re]
    rw [hread]
    have hww := formMetricPair_self_pos n w hw
    refine ⟨mul_nonneg hr hww.le, ?_⟩
    exact fun hzero => hz ((mul_eq_zero.mp hzero).resolve_right hww.ne')
  rw [fubiniStudyBettiFunctional_formClass X k t]
  have hReal : (∫ x, (projectiveFormPointPair X n ω.val t.val.val x).re ∂projectiveMetricVolume X) =
      (projectiveL2Pair X n ω t.val).re :=
    integral_re (projectiveFormPointPair_integrable X n ω t.val)
  have hNonneg : 0 ≤ (projectiveL2Pair X n ω t.val).re :=
    hReal ▸ integral_nonneg (fun x => (hpos x).1)
  apply lt_of_le_of_ne hNonneg
  intro hZero
  have hz := (projectiveL2Pair_re_zero_iff_of_pointwise_nonneg X n ω t.val
    (fun x => (hpos x).1)).mp hZero.symm
  apply ha
  apply SmoothManifoldForm.ext
  intro x
  exact (hpos x).2 (hz x)

#print axioms projectiveKahlerTop_strict_positive_ray

end
end Mumford.Betti
