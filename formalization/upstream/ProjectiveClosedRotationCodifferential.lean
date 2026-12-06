import OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian

/-! The infinitesimal rotation commutator with the projective
codifferential is locally exact on closed forms. Its exterior derivative
therefore vanishes globally. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open scoped ContDiff _root_.Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (X : SmoothProjectivePresentation)
  [∀ j : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety j).analyticSpace]
  [∀ j : irreducibleComponents X.carrier, BorelSpace (X.componentVariety j).analyticSpace]

/-- The actual global adjoint to the exterior derivative on the components. -/
def componentCodifferential (n : ℕ) : X.componentForms (n + 1) →ₗ[ℂ] X.componentForms n :=
  LinearMap.pi fun j =>
    (AdjointAlgebra.Constructions.projectiveCodifferential (X.componentVariety j) n).comp
      (LinearMap.proj j)

theorem componentExteriorDerivative_rotation_codifferential (n : ℕ)
    (g : X.componentForms (n + 1 + 1)) (hg : X.componentExteriorDerivative (n + 1 + 1) g = 0) :
    X.componentExteriorDerivative (n + 1)
        (ComponentRotation.Constructions.componentRotation X (n + 1)
          (componentCodifferential X (n + 1) g)) =
      X.componentExteriorDerivative (n + 1)
        (componentCodifferential X (n + 1)
          (ComponentRotation.Constructions.componentRotation X (n + 1 + 1) g)) := by
  funext j
  apply SmoothManifoldForm.ext
  intro x
  let V := X.componentVariety j
  let e := chartAt V.analyticModel x
  have he := chart_mem_atlas V.analyticModel x
  have hx := mem_chart_source V.analyticModel x
  let E := varietyEuclideanModel V
  let U := varietyEuclideanDomain V e
  let z := MeasureVolume.Constructions.chartCoordinateForward V e x
  have hz : z ∈ U := MeasureVolume.Constructions.chartCoordinateForward_mem V e x hx
  let a := EuclideanForms.Constructions.euclideanChartForm V e (n + 1 + 1) (g j).val
  let K := ProjectiveLocal.Constructions.projectiveLefschetzChartOperator V e
  let C := ComplexRotationDifferentials.Constructions.complexFormRotation (E := E)
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let δ := componentCodifferential X (n + 1)
  let θ := ComponentRotation.Constructions.componentRotation X (n + 1) (δ g)
  let ξ := δ (ComponentRotation.Constructions.componentRotation X (n + 1 + 1) g)
  let b := fun y => K n y (a y)
  have ha : ContDiffOn ℝ ∞ a U :=
    EuclideanForms.Constructions.euclideanChartForm_smooth V e he (n + 1 + 1) (g j)
  have hb : ContDiffOn ℝ ∞ b U :=
    ProjectiveLocal.Constructions.projectiveLefschetzChartOperator_smooth_apply V e he n a ha
  have heq : Set.EqOn
      (EuclideanForms.Constructions.euclideanChartForm V e (n + 1) (θ j - ξ j).val)
      (fun y => -extDeriv b y) U := by
    intro y hy
    let evaluation := ComponentRotationCharts.Constructions.componentEuclideanChartEval X (n + 1) j e y
    change evaluation (θ - ξ) = _
    rw [map_sub]
    have hθ : evaluation θ = C (n + 1)
        (ExteriorConstantBracket.Constructions.lefschetzTwistedBracket n J
          (K (n + 1)) (K n) a y) := by
      dsimp only [evaluation, θ]
      rw [ComponentRotationCharts.Constructions.componentRotation_euclideanChart
        X (n + 1) j e he y hy]
      exact congrArg (C (n + 1))
        (ProjectiveLocal.Constructions.projectiveCodifferential_local V e he (n + 1) (g j) hy)
    have hξ : evaluation ξ =
        ExteriorConstantBracket.Constructions.lefschetzTwistedBracket n J
          (K (n + 1)) (K n) (fun z => C (n + 1 + 1) (a z)) y := by
      let cg := ComponentRotation.Constructions.componentRotation X (n + 1 + 1) g
      change EuclideanForms.Constructions.euclideanChartForm V e (n + 1)
        (AdjointAlgebra.Constructions.projectiveCodifferential V (n + 1) (cg j)).val y = _
      rw [ProjectiveLocal.Constructions.projectiveCodifferential_local V e he (n + 1) (cg j) hy]
      change ProjectiveLocal.Constructions.projectiveLocalCodifferential V e (n + 1) _ y =
        ProjectiveLocal.Constructions.projectiveLocalCodifferential V e (n + 1) _ y
      apply ProjectiveLocal.Constructions.projectiveLocalCodifferential_eqOn V e (n + 1) _ hy
      intro w hw
      exact ComponentRotationCharts.Constructions.componentRotation_euclideanChart
        X (n + 1 + 1) j e he w hw g
    have hda : extDeriv a y = 0 := by
      rw [← EuclideanForms.Constructions.euclideanChartForm_d V e he (n + 1 + 1) (g j) y hy]
      have hgj : SmoothManifoldForm.d (g j) = 0 := congrFun hg j
      rw [hgj]
      ext v
      rfl
    rw [hθ, hξ]
    rw [LefschetzBracketRotation.Constructions.lefschetzTwistedBracket_rotation
      (stdOrthonormalBasis ℝ E).toBasis n (K n) (K (n + 1)) a U.isOpen hy
      (ExteriorConstantBracket.Constructions.smoothField_differentiableAt U.isOpen ha hy)
      (ExteriorConstantBracket.Constructions.smoothField_differentiableAt U.isOpen hb hy)
      (fun _ hw => ProjectiveLocal.Constructions.projectiveLefschetzChartOperator_rotation V e he n hw)
      (ProjectiveLocal.Constructions.projectiveLefschetzChartOperator_rotation V e he (n + 1) hy)]
    simp [ExteriorConstantBracket.Constructions.lefschetzTwistedBracket,
      ExteriorConstantBracket.Constructions.directionalExteriorDerivative_twisted,
      ExteriorConstantBracket.Constructions.directionalExteriorDerivative_id, hda, b]
    rfl
  have hc : SmoothManifoldForm.d (θ j - ξ j) x = 0 := by
    have hf : (EuclideanForms.Constructions.euclideanChartForm V e (n + 1) (θ j - ξ j).val) =ᶠ[𝓝 z]
        (fun y => -extDeriv b y) := by
      filter_upwards [U.isOpen.mem_nhds hz] with y hy
      exact heq hy
    have hdd : extDeriv (extDeriv b) z = 0 := by
      simpa only [ExteriorConstantBracket.Constructions.directionalExteriorDerivative_id] using
        ExteriorConstantBracket.Constructions.directionalExteriorDerivative_squared n
          (ContinuousLinearMap.id ℝ E) b (hb.contDiffAt (U.isOpen.mem_nhds hz))
    have hd : extDeriv (fun y => -extDeriv b y) z = 0 := by
      rw [← ExteriorConstantBracket.Constructions.directionalExteriorDerivative_id (n + 1),
        ExteriorConstantBracket.Constructions.directionalExteriorDerivative_neg,
        ExteriorConstantBracket.Constructions.directionalExteriorDerivative_id, hdd, neg_zero]
    apply ChartCoefficientFaithful.Constructions.euclideanChartCoefficients_eq_at V e he
      (n + 1 + 1) _ (0 : SmoothManifoldForm V.analyticModel V.analyticSpace (n + 1 + 1)) x hx
    apply congrArg (SymbolDifferential.Constructions.exteriorCoordinateEquiv
      (stdOrthonormalBasis ℝ E).toBasis (n + 1 + 1))
    rw [EuclideanForms.Constructions.euclideanChartForm_d V e he (n + 1) (θ j - ξ j) z hz,
      LocalLaplacianLocality.Constructions.extDeriv_congr_of_eventuallyEq (n + 1) hf, hd]
    ext v
    rfl
  rw [map_sub] at hc
  change SmoothManifoldForm.d (θ j) x - SmoothManifoldForm.d (ξ j) x = 0 at hc
  exact sub_eq_zero.mp hc

#print axioms componentExteriorDerivative_rotation_codifferential

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
