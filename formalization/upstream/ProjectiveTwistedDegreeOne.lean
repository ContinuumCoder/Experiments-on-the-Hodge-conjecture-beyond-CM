import MumfordUpstream.ProjectiveTwistedConjugation

/-! The last degree in the Čech correction is handled by the
degree-zero term of the Kähler codifferential identity. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.HodgeTheory.Decomposition
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotationCharts.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open scoped ContDiff _root_.Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 1200

variable (X : SmoothProjectivePresentation)
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

theorem componentTwistedDerivative_local (n : ℕ) (a : X.componentForms n)
    (c : irreducibleComponents X.carrier)
    (e : OpenPartialHomeomorph (X.componentVariety c).analyticSpace (X.componentVariety c).analyticModel)
    (he : e ∈ atlas (X.componentVariety c).analyticModel (X.componentVariety c).analyticSpace)
    {z : varietyEuclideanModel (X.componentVariety c)}
    (hz : z ∈ varietyEuclideanDomain (X.componentVariety c) e) :
    componentEuclideanChartEval X (n+1) c e z (componentTwistedDerivative X n a) =
      -CovectorSymbolAction.Constructions.twistedExteriorDerivative n
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
        (fun y => componentEuclideanChartEval X n c e y a) z := by
  let V := X.componentVariety c
  let E := varietyEuclideanModel V
  let U := varietyEuclideanDomain V e
  let J := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : E →L[ℝ] E)
  let f := fun y => componentEuclideanChartEval X n c e y a
  let g := fun y => componentEuclideanChartEval X n c e y (componentRotation X n a)
  let C := ComplexRotationDifferentials.Constructions.complexFormRotation (E := E)
  change componentEuclideanChartEval X (n+1) c e z
    (componentRotation X (n+1) (X.componentExteriorDerivative n a) -
      X.componentExteriorDerivative n (componentRotation X n a)) = -_
  rw [map_sub,componentRotation_euclideanChart X (n+1) c e he z hz]
  have hd (u : X.componentForms n) :
      componentEuclideanChartEval X (n+1) c e z (X.componentExteriorDerivative n u) =
        extDeriv (fun y => componentEuclideanChartEval X n c e y u) z :=
    euclideanChartForm_d V e he n (u c) z hz
  rw [hd,hd]
  change C (n+1) (extDeriv f z) - extDeriv g z = -CovectorSymbolAction.Constructions.twistedExteriorDerivative n J f z
  have hfg : g =ᶠ[𝓝 z] fun y => C n (f y) := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact componentRotation_euclideanChart X n c e he y hy a
  rw [Filter.EventuallyEq.extDeriv_eq hfg]
  have hf : ContDiffOn ℝ ∞ f U := euclideanChartForm_smooth V e he n (a c)
  exact ComplexRotationDifferentials.Constructions.complexFormRotation_exterior
    (stdOrthonormalBasis ℝ E).toBasis n f
    (ExteriorConstantBracket.Constructions.smoothField_differentiableAt U.isOpen hf hz)

theorem ddcExact_degree_one_zero (a : X.componentClosedForms 1)
    (ha : X.closedFormBettiClass 1 a = 0) (hC : componentTwistedDerivative X 1 a.val = 0) :
    a.val = 0 := by
  have hδ : componentCodifferential X 0 a.val = 0 := by
    funext c
    apply SmoothManifoldForm.ext
    intro x
    let V := X.componentVariety c
    let e := chartAt V.analyticModel x
    have he := chart_mem_atlas V.analyticModel x
    have hx := mem_chart_source V.analyticModel x
    let z := chartCoordinateForward V e x
    have hz : z ∈ varietyEuclideanDomain V e := chartCoordinateForward_mem V e x hx
    let f := fun y => componentEuclideanChartEval X 1 c e y a.val
    have hzC : CovectorSymbolAction.Constructions.twistedExteriorDerivative 1
        (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) f z = 0 := by
      have h := componentTwistedDerivative_local X 1 a.val c e he hz
      rw [hC,map_zero,eq_comm,neg_eq_zero] at h
      exact h
    have hδ := ProjectiveLocal.Constructions.projectiveCodifferential_local V e he 0 (a.val c) hz
    change euclideanChartForm V e 0 ((componentCodifferential X 0 a.val) c).val z =
      ProjectiveLocal.Constructions.projectiveLefschetzChartOperator V e 0 z
        (CovectorSymbolAction.Constructions.twistedExteriorDerivative 1 (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) f z)
      at hδ
    rw [hzC,map_zero] at hδ
    apply euclideanChartCoefficients_eq_at V e he 0 _ _ x hx
    exact congrArg (SymbolDifferential.Constructions.exteriorCoordinateEquiv
      (stdOrthonormalBasis ℝ (varietyEuclideanModel V)).toBasis 0) hδ
  have hd : X.componentExteriorDerivative 1 a.val = 0 :=
    funext ((X.mem_componentClosedForms_iff _ _).mp a.property)
  have hLap : componentPositiveLaplacian X 0 a.val = 0 := by
    change X.componentExteriorDerivative 0 (componentCodifferential X 0 a.val) +
      componentCodifferential X 1 (X.componentExteriorDerivative 1 a.val) = 0
    rw [hδ,hd]
    simp only [map_zero, zero_add]
  let u : ComponentHarmonicTypes.Constructions.ComponentHarmonics X 0 := ⟨a.val,hLap⟩
  have huv : componentHarmonicToClosed X 0 u = a := Subtype.ext rfl
  have hu : componentHarmonicBettiClass X 0 u = componentHarmonicBettiClass X 0 0 := by
    change X.closedFormBettiClass 1 (componentHarmonicToClosed X 0 u) =
      componentHarmonicBettiClass X 0 0
    exact (congrArg (X.closedFormBettiClass 1) huv).trans
      (ha.trans (map_zero (componentHarmonicBettiClass X 0)).symm)
  have hz := componentHarmonicBettiClass_injective X 0 hu
  exact congrArg (fun v : ComponentHarmonicTypes.Constructions.ComponentHarmonics X 0 => v.val) hz

#print axioms componentTwistedDerivative_local
#print axioms ddcExact_degree_one_zero

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
