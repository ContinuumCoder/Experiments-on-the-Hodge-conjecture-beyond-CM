import OAI.Analysis.HodgeTheory.Decomposition.Form
import OAI.Analysis.HodgeTheory.Decomposition.MetricCoefficients

/-! A nonnegative projective metric pairing is detected by its integral. -/

namespace Mumford.Betti

open MeasureTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition.Form.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MetricCoefficients.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveFormMetric.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- If the real part of a projective form pairing is nonnegative on
every tangent fibre, a zero real integral forces pointwise vanishing. -/
theorem projectiveL2Pair_re_zero_iff_of_pointwise_nonneg (X : IntegralProjectiveVariety) (n : ℕ)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (a b : SmoothManifoldForm X.analyticModel X.analyticSpace n)
    (h : ∀ x, 0 ≤ (projectiveFormPointPair X n a.val b.val x).re) :
    (projectiveL2Pair X n a b).re = 0 ↔
      ∀ x, (projectiveFormPointPair X n a.val b.val x).re = 0 := by
  let φ (x : X.analyticSpace) := (projectiveFormPointPair X n a.val b.val x).re
  have hInt := projectiveFormPointPair_integrable X n a b
  have hReal : (∫ x, φ x ∂projectiveMetricVolume X) = (projectiveL2Pair X n a b).re :=
    integral_re hInt
  constructor
  · intro hz
    have hz' : (∫ x, φ x ∂projectiveMetricVolume X) = 0 := hReal.trans hz
    have hAE := (integral_eq_zero_iff_of_nonneg h (Complex.reCLM.integrable_comp hInt)).mp hz'
    have hAll := Measure.eq_of_ae_eq hAE
      (Complex.continuous_re.comp (projectiveFormPointPair_continuous X n a b)) continuous_const
    exact fun x => congrFun hAll x
  · intro hz
    rw [← hReal, show φ = 0 from funext hz]
    simpa only [Pi.zero_apply] using (integral_zero (α := X.analyticSpace) (μ := projectiveMetricVolume X) (G := ℝ))

#print axioms projectiveL2Pair_re_zero_iff_of_pointwise_nonneg

end
end Mumford.Betti
