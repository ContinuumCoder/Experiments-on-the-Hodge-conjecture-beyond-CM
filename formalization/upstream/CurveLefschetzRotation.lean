import MumfordUpstream.BettiPushforward
import OAI.Analysis.DifferentialForms.Manifold.CovectorAction
import OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful
import OAI.Analysis.HodgeTheory.Decomposition.ComplexRotationDifferentials
import OAI.Analysis.HodgeTheory.Decomposition.ProjectiveLocal

/-! The infinitesimal complex rotation of a degree-three form is a finite
linear combination of actual smooth scalar pullbacks. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.EuclideanMetric.CM.Construction
open OAI.Analysis.HodgeTheory.Decomposition.ComplexRotationDifferentials.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ChartCoefficientFaithful.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.LocalLaplacianLocality.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.MeasureVolume.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ProjectiveLocal.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions
open scoped Topology
open OAI.Analysis.HodgeTheory.Decomposition.EuclideanForms.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.CovectorConnection.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

private def rotationInterpolation {A : Type*} [AddCommGroup A] [Module ℝ A] (f : ℝ → A) : A :=
  (1 / 12 : ℝ) • ((8 : ℝ) • (f 1 - f (-1)) - (f 2 - f (-2)))

private theorem rotationInterpolation_degreeThree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (a : FormValue E 3) :
    rotationInterpolation (fun t => a.compContinuousLinearMap (ContinuousLinearMap.id ℝ E + t • J)) =
      covectorInfinitesimalAction 3 J a := by
  ext v
  let W (s : Finset (Fin 3)) := a (s.piecewise (J ∘ v) v)
  have hPow (t : ℝ) : a (fun i => v i + t • J (v i)) = ∑ s : Finset (Fin 3), t ^ s.card • W s := by
    have h := a.toContinuousMultilinearMap.toMultilinearMap.map_add_univ (fun i => t • J (v i)) v
    change a (fun i => t • J (v i) + v i) = ∑ s : Finset (Fin 3), a (s.piecewise (fun i => t • J (v i)) v) at h
    simp_rw [add_comm (t • J (v _)) (v _)] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro s _
    let m := s.piecewise (J ∘ v) v
    have hm : s.piecewise (fun i => t • J (v i)) v = s.piecewise (fun i => t • m i) m := by
      funext i
      by_cases hi : i ∈ s <;> simp [m, hi]
    rw [hm]
    exact (a.toContinuousMultilinearMap.toMultilinearMap.map_piecewise_smul (fun _ => t) m s).trans
      (by simp [W, m])
  have hCoeff (s : Finset (Fin 3)) :
      rotationInterpolation (fun t => t ^ s.card • W s) = if s.card = 1 then W s else 0 := by
    have hs : s.card ≤ 3 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin 3)
    unfold rotationInterpolation
    rw [← sub_smul, ← sub_smul, smul_smul, ← sub_smul, smul_smul]
    generalize s.card = k at hs ⊢
    interval_cases k <;> norm_num
  change rotationInterpolation (fun t => a (fun i => v i + t • J (v i))) = _
  rw [covectorInfinitesimalAction_apply]
  conv_lhs => simp only [rotationInterpolation, hPow]
  calc
    _ = ∑ s : Finset (Fin 3), rotationInterpolation (fun t => t ^ s.card • W s) := by
      unfold rotationInterpolation
      rw [← Finset.smul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
      simp only [Finset.sum_sub_distrib]
    _ = ∑ s : Finset (Fin 3), if s.card = 1 then W s else 0 := Finset.sum_congr rfl fun s _ => hCoeff s
    _ = ∑ i : Fin 3, W {i} := by
      rw [← Finset.sum_filter]
      change ∑ s ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun s => s.card = 1), W s = _
      rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one]
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg a
      funext j
      by_cases h : j = i <;> simp [Function.update, h]

private def scalarPerturbation (t : ℝ) : ℂˣ := Units.mk0 (1 + (t : ℂ) * Complex.I) (by
  intro h
  have hr := congrArg Complex.re h
  simp at hr)

private def projectiveRotationThree (X : Variety)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3) :
    SmoothManifoldForm X.analyticModel X.analyticSpace 3 :=
  rotationInterpolation (fun t => SmoothManifoldForm.complexAction (scalarPerturbation t)⁻¹ a)

private def chartFormThree (X : Variety) (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (z : varietyEuclideanModel X) : SmoothManifoldForm X.analyticModel X.analyticSpace 3 →ₗ[ℝ]
      FormValue (varietyEuclideanModel X) 3 where
  toFun a := euclideanChartForm X e 3 a.val z
  map_add' a b := by ext v; rfl
  map_smul' c a := by ext v; rfl

theorem projectiveRotationThree_chart (X : Variety) (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3)
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    euclideanChartForm X e 3 (projectiveRotationThree X a).val z =
      complexFormRotation 3 (euclideanChartForm X e 3 a.val z) := by
  let J : varietyEuclideanModel X →L[ℝ] varietyEuclideanModel X := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hAction (t : ℝ) :
      chartFormThree X e z (SmoothManifoldForm.complexAction (scalarPerturbation t)⁻¹ a) =
        (chartFormThree X e z a).compContinuousLinearMap (ContinuousLinearMap.id ℝ _ + t • J) := by
    change ((a.val.complexAction (scalarPerturbation t)⁻¹).inChart e (varietyEuclideanCoordinates X z)).compContinuousLinearMap
      ((varietyEuclideanCoordinates X).toContinuousLinearMap.restrictScalars ℝ) = _
    rw [RawManifoldForm.complexAction_inChart _ _ e he hz]
    ext v
    change a.val.inChart e (varietyEuclideanCoordinates X z)
      (fun i => (↑(((scalarPerturbation t)⁻¹)⁻¹) : ℂ) • varietyEuclideanCoordinates X (v i)) =
        a.val.inChart e (varietyEuclideanCoordinates X z)
          (fun i => varietyEuclideanCoordinates X (v i + t • (Complex.I • v i)))
    congr 1
    funext i
    rw [inv_inv]
    change (1 + (t : ℂ) * Complex.I) • varietyEuclideanCoordinates X (v i) = _
    rw [add_smul, one_smul, map_add, ← algebraMap_smul ℂ t, map_smul, map_smul, mul_smul]
    rfl
  change chartFormThree X e z (projectiveRotationThree X a) = _
  simp only [projectiveRotationThree, rotationInterpolation, map_sub, map_smul, hAction]
  exact rotationInterpolation_degreeThree J _

private theorem projectiveRotationThree_laplacian (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3) :
    projectiveRotationThree X (projectivePositiveLaplacian X 2 a) =
      projectivePositiveLaplacian X 2 (projectiveRotationThree X a) := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  let z := chartCoordinateForward X e x
  have hz : z ∈ varietyEuclideanDomain X e := chartCoordinateForward_mem X e x hx
  have heq : Set.EqOn (euclideanChartForm X e 3 (projectiveRotationThree X a).val)
      (fun y => complexFormRotation 3 (euclideanChartForm X e 3 a.val y)) (varietyEuclideanDomain X e) :=
    fun _ hy => projectiveRotationThree_chart X e he a hy
  have hc : euclideanChartForm X e 3 (projectiveRotationThree X (projectivePositiveLaplacian X 2 a)).val z =
      euclideanChartForm X e 3 (projectivePositiveLaplacian X 2 (projectiveRotationThree X a)).val z := by
    rw [projectiveRotationThree_chart X e he _ hz, projectivePositiveLaplacian_chart X e he 2 a hz,
      projectivePositiveLaplacian_chart X e he 2 (projectiveRotationThree X a) hz,
      projectiveLocalHodgeOperator_eqOn X e 2 heq hz]
    exact projectiveLocalHodgeOperator_rotation X e he 2 _ (euclideanChartForm_smooth X e he 3 a) hz
  apply euclideanChartCoefficients_eq_at X e he 3 _ _ x hx
  exact congrArg (exteriorCoordinateEquiv (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis 3) hc

theorem twistedExteriorDerivative_eq_zero_of_projective_harmonic (X : Variety)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace]
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel) (he : e ∈ atlas X.analyticModel X.analyticSpace)
    (a : SmoothManifoldForm X.analyticModel X.analyticSpace 3) (ha : projectivePositiveLaplacian X 2 a = 0)
    {z : varietyEuclideanModel X} (hz : z ∈ varietyEuclideanDomain X e) :
    twistedExteriorDerivative 3 (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) (euclideanChartForm X e 3 a.val) z = 0 := by
  let r := projectiveRotationThree X a
  have hr : projectivePositiveLaplacian X 2 r = 0 := by
    rw [← projectiveRotationThree_laplacian X a, ha]
    simp [projectiveRotationThree, rotationInterpolation]
  have hd := (projectivePositiveLaplacian_eq_zero_iff X 2 a).mp ha |>.1
  have hdr := (projectivePositiveLaplacian_eq_zero_iff X 2 r).mp hr |>.1
  have heq : euclideanChartForm X e 3 r.val =ᶠ[𝓝 z]
      fun y => complexFormRotation 3 (euclideanChartForm X e 3 a.val y) := by
    filter_upwards [(varietyEuclideanDomain X e).isOpen.mem_nhds hz] with y hy
    exact projectiveRotationThree_chart X e he a hy
  have hDa : extDeriv (euclideanChartForm X e 3 a.val) z = 0 := by
    rw [← euclideanChartForm_d X e he 3 a z hz, hd]
    ext v
    rfl
  have hDr : extDeriv (fun y => complexFormRotation 3 (euclideanChartForm X e 3 a.val y)) z = 0 := by
    rw [← extDeriv_congr_of_eventuallyEq 3 heq, ← euclideanChartForm_d X e he 3 r z hz, hdr]
    ext v
    rfl
  have hs := ((euclideanChartForm_smooth X e he 3 a).contDiffAt
    ((varietyEuclideanDomain X e).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have h := complexFormRotation_exterior (stdOrthonormalBasis ℝ (varietyEuclideanModel X)).toBasis 3
    (euclideanChartForm X e 3 a.val) hs
  rw [hDa, hDr, map_zero, sub_zero, zero_eq_neg] at h
  exact h

#print axioms rotationInterpolation_degreeThree
#print axioms projectiveRotationThree_chart
#print axioms twistedExteriorDerivative_eq_zero_of_projective_harmonic

end
end Mumford.Betti
