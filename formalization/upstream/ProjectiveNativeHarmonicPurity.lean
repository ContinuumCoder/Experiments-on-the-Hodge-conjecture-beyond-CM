import MumfordUpstream.ProjectiveTypeProjection
import OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonic

/-! The harmonic representative of a pure class on the chosen projective
embedding retains its bidegree. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComplexRotationDifferentials.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonic.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.LocalLaplacianLocality.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveCovectorConnection.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveLocal.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions
open scoped Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5100
set_option maxHeartbeats 2600000

variable (X : IntegralProjectiveVariety)

private theorem projectiveRotation_euclideanChart (n : ℕ) (a : ProjectiveForms X n)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (z : varietyEuclideanModel X) (hz : z ∈ varietyEuclideanDomain X e) :
    euclideanChartForm X e n (projectiveRotation X n a).val z =
      complexFormRotation n (euclideanChartForm X e n a.val z) := by
  let F : ProjectiveForms X n →ₗ[ℂ] _ :=
    { toFun u := euclideanChartForm X e n u.val z
      map_add' u v := by ext w; rfl
      map_smul' c u := by ext w; rfl }
  have hi (i : Bidegree n) :
      complexFormRotation n (F (projectiveTypeProjection X n i a)) =
        typeRotationEigenvalue i • F (projectiveTypeProjection X n i a) := by
    rcases i with ⟨⟨p,q⟩, h⟩
    change p+q=n at h
    subst n
    apply covectorInfinitesimalRotation_pure p q
    apply euclideanChartForm_pure X e he p q _ _ hz
    intro f hf y hy
    exact projectiveTypeProjection_pure X (p+q) ⟨(p,q),rfl⟩ a f hf y hy
  change F (projectiveRotation X n a) = complexFormRotation n (F a)
  rw [projectiveRotation, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul]
  simp_rw [← hi]
  rw [← map_sum, ← map_sum, sum_projectiveTypeProjection X n a]

variable [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]

theorem projectivePositiveLaplacian_rotation_native (n : ℕ) (a : ProjectiveForms X (n+1)) :
    projectiveRotation X (n+1) (projectivePositiveLaplacian X n a) =
      projectivePositiveLaplacian X n (projectiveRotation X (n+1) a) := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hz : z ∈ varietyEuclideanDomain X e := chartCoordinateForward_mem X e x hx
  have hlocal : Set.EqOn
      (euclideanChartForm X e (n+1) (projectiveRotation X (n+1) a).val)
      (fun y => complexFormRotation (n+1) (euclideanChartForm X e (n+1) a.val y))
      (varietyEuclideanDomain X e) :=
    fun y hy => projectiveRotation_euclideanChart X (n+1) a e he y hy
  have hr :
      euclideanChartForm X e (n+1) (projectiveRotation X (n+1) (projectivePositiveLaplacian X n a)).val z =
      euclideanChartForm X e (n+1) (projectivePositiveLaplacian X n (projectiveRotation X (n+1) a)).val z := by
    rw [projectiveRotation_euclideanChart X (n+1) (projectivePositiveLaplacian X n a) e he z hz,
      projectivePositiveLaplacian_chart X e he n a hz,
      projectivePositiveLaplacian_chart X e he n (projectiveRotation X (n+1) a) hz,
      projectiveLocalHodgeOperator_eqOn X e n hlocal hz]
    exact projectiveLocalHodgeOperator_rotation X e he n _
      (euclideanChartForm_smooth X e he (n+1) a) hz
  apply euclideanChartCoefficients_eq_at X e he (n+1) _ _ x hx
  exact congrArg (exteriorCoordinateEquiv (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis (n+1)) hr

/-- The actual smooth Green decomposition preserves the pure bidegree
of a form on an integral projective variety with its chosen metric. -/
theorem projectiveSmoothHarmonicPart_pure_native (n : ℕ) (i : Bidegree (n+1))
    (a : ProjectiveForms X (n+1)) (ha : a ∈ projectivePureForms X (n+1) i) :
    projectiveSmoothHarmonicPart X n a ∈ projectivePureForms X (n+1) i := by
  let H := projectiveSmoothHarmonicPart X n a
  let G := projectiveSmoothGreen X n a
  let R := projectiveRotation X (n+1)
  let χ := typeRotationEigenvalue i
  let D := projectivePositiveLaplacian X n
  have hDa : D G = a - H := projectiveSmoothGreen_laplacian X n a
  have hDH : D H = 0 :=
    (projectivePositiveLaplacian_eq_zero_iff X n H).mpr (projectiveSmoothHarmonicPart_closed_coclosed X n a)
  have hRa : R a = χ • a := (projectiveRotation_eigen_iff X (n+1) i a).2 ha
  have hr (b : ProjectiveForms X (n+1)) : R (D b) = D (R b) :=
    projectivePositiveLaplacian_rotation_native X n b
  have hZ : R H - χ • H = 0 := by
    apply projective_harmonic_laplacian_range_zero X n _ (χ • G - R G)
    · rw [map_sub, map_smul, ← hr H, hDH, map_zero, smul_zero, sub_zero]
    · rw [map_sub, map_smul, ← hr G, hDa, map_sub, hRa, smul_sub]
      abel
  exact (projectiveRotation_eigen_iff X (n+1) i H).1 (sub_eq_zero.mp hZ)

#print axioms projectiveSmoothHarmonicPart_pure_native

theorem twistedExteriorDerivative_eq_zero_of_native_harmonic (n : ℕ)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (a : ProjectiveForms X (n+1)) (ha : projectivePositiveLaplacian X n a = 0)
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    twistedExteriorDerivative (n+1) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
      (euclideanChartForm X e (n+1) a.val) z = 0 := by
  let r := projectiveRotation X (n+1) a
  have hr : projectivePositiveLaplacian X n r = 0 := by
    change projectivePositiveLaplacian X n (projectiveRotation X (n+1) a) = 0
    rw [← projectivePositiveLaplacian_rotation_native X n a, ha, map_zero]
  have hd := (projectivePositiveLaplacian_eq_zero_iff X n a).mp ha |>.1
  have hdr := (projectivePositiveLaplacian_eq_zero_iff X n r).mp hr |>.1
  have heq : euclideanChartForm X e (n+1) r.val =ᶠ[𝓝 z]
      fun y => complexFormRotation (n+1) (euclideanChartForm X e (n+1) a.val y) := by
    filter_upwards [(varietyEuclideanDomain X e).isOpen.mem_nhds hz] with y hy
    exact projectiveRotation_euclideanChart X (n+1) a e he y hy
  have hDa : extDeriv (euclideanChartForm X e (n+1) a.val) z = 0 := by
    rw [← euclideanChartForm_d X e he (n+1) a z hz, hd]
    ext v
    rfl
  have hDr : extDeriv (fun y => complexFormRotation (n+1) (euclideanChartForm X e (n+1) a.val y)) z = 0 := by
    rw [← extDeriv_congr_of_eventuallyEq (n+1) heq, ← euclideanChartForm_d X e he (n+1) r z hz, hdr]
    ext v
    rfl
  have hs := ((euclideanChartForm_smooth X e he (n+1) a).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := complexFormRotation_exterior (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis (n+1)
    (euclideanChartForm X e (n+1) a.val) hs
  rw [hDa, hDr, map_zero, sub_zero, zero_eq_neg] at h
  exact h

#print axioms twistedExteriorDerivative_eq_zero_of_native_harmonic

end
end Mumford.Betti
