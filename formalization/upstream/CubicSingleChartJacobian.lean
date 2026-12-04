import MumfordUpstream.CubicProjectiveRegularChart
import MumfordUpstream.CubicMovingAmbientChart

/-! The projective critical equations are independent of the choice of an
affine chart containing the point. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter MvPolynomial Topology Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The homogeneous gradient is zero exactly when the local analytic
derivative vanishes at a point of the cubic. -/
theorem cubicAnalyticEquation_fderiv_zero_iff
    (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (x : AmbientModel)
    (h₀ : cubicAnalyticEquation A a x = 0) :
    fderiv ℂ (cubicAnalyticEquation A a) x = 0 ↔ ∀ j,
      eval (dehomogenizedLift a.2 (modelToPatch a.2 x)) (pderiv j (cubicAnalyticChartPolynomial A a.1)) = 0 := by
  let e := modelToPatch a.2
  let g (u : ProjectivePatchIndex a.2 → ℂ) := eval (dehomogenizedLift a.2 u) (cubicAnalyticChartPolynomial A a.1)
  have hg : g = cubicAnalyticEquation A a ∘ e.symm := by
    funext u
    simp [g,cubicAnalyticEquation,e]
  have heuler := cubicAnalyticChartPolynomial_fibreEuler A a.1 (dehomogenizedLift a.2 (e x))
  change _ = 3 * cubicAnalyticEquation A a x at heuler
  rw [h₀,mul_zero] at heuler
  rw [← dehomogenizedPolynomial_fderiv_zero_iff a.2 _ _ heuler]
  change fderiv ℂ (cubicAnalyticEquation A a) x = 0 ↔ fderiv ℂ g (e x) = 0
  let F := cubicAnalyticEquation A a
  have hFd (y : AmbientModel) : DifferentiableAt ℂ F y :=
    ((cubicAnalyticEquation_contDiff A a 1).differentiable (by norm_num)) y
  have hgd : DifferentiableAt ℂ g (e x) := by
    rw [hg]
    exact (hFd _).comp _ e.symm.differentiable.differentiableAt
  constructor
  · intro h
    change fderiv ℂ F x = 0 at h
    have hD : HasFDerivAt F (0 : AmbientModel →L[ℂ] ℂ) (e.symm (e x)) := by
      rw [e.symm_apply_apply]
      simpa only [h] using (hFd x).hasFDerivAt
    have hC := hD.comp (e x) e.symm.toContinuousLinearMap.hasFDerivAt
    rw [hg]
    simpa only [ContinuousLinearMap.zero_comp] using hC.fderiv
  · intro h
    have hD : HasFDerivAt g (0 : (ProjectivePatchIndex a.2 → ℂ) →L[ℂ] ℂ) (e x) := by
      simpa only [h] using hgd.hasFDerivAt
    have hC := hD.comp x e.toContinuousLinearMap.hasFDerivAt
    have hEq : g ∘ e = F := by
      funext y
      rfl
    simpa only [hEq, ContinuousLinearMap.zero_comp] using hC.fderiv

private theorem cubic_critical_transitions (A : CubicCoefficients ℂ) (a b : AmbientChartIndex)
    (x : AmbientModel) (hx : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source)
    (h₀ : cubicAnalyticEquation A a x = 0)
    (hd : fderiv ℂ (cubicAnalyticEquation A a) x = 0) :
    let y := ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)) x
    cubicAnalyticEquation A b y = 0 ∧ fderiv ℂ (cubicAnalyticEquation A b) y = 0 := by
  let e := (ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)
  have hEq : (cubicAnalyticEquation A b ∘ e) =ᶠ[𝓝 x]
      (fun u => ambientDefiningFactor a b u * cubicAnalyticEquation A a u) := by
    filter_upwards [e.open_source.mem_nhds hx] with u hu
    exact cubicAnalyticEquation_overlap A a b u hu
  have hfa : HasFDerivAt (cubicAnalyticEquation A a) (0 : AmbientModel →L[ℂ] ℂ) x := by
    have ha := (cubicAnalyticEquation_contDiff A a 1).differentiable (by norm_num) x
    rw [← hd]
    exact ha.hasFDerivAt
  have hmul : DifferentiableAt ℂ (ambientDefiningFactor a b) x :=
    ((ambientDefiningFactor_contDiffOn a b 1).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hP : HasFDerivAt (cubicAnalyticEquation A b ∘ e) (0 : AmbientModel →L[ℂ] ℂ) x := by
    apply HasFDerivAt.congr_of_eventuallyEq _ hEq
    convert hmul.hasFDerivAt.mul hfa using 1
    ext v
    simp [h₀]
  have hy : e x ∈ e.target := e.map_source hx
  have hInv : e.symm = (ambientAnalyticChart b).symm.trans (ambientAnalyticChart a) := by
    simp [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  have hID : DifferentiableAt ℂ e.symm (e x) := by
    have h := ambientAnalyticChart_transition_contDiffOn b a 1
    rw [← hInv] at h
    exact (h.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hD : HasFDerivAt ((cubicAnalyticEquation A b ∘ e) ∘ e.symm) (0 : AmbientModel →L[ℂ] ℂ) (e x) := by
    have h : HasFDerivAt (cubicAnalyticEquation A b ∘ e) (0 : AmbientModel →L[ℂ] ℂ) (e.symm (e x)) := by
      rwa [e.left_inv hx]
    simpa only [ContinuousLinearMap.zero_comp] using h.comp (e x) hID.hasFDerivAt
  have he : (cubicAnalyticEquation A b) =ᶠ[𝓝 (e x)] ((cubicAnalyticEquation A b ∘ e) ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds hy] with y hy
    simp only [Function.comp_apply, e.right_inv hy]
  have hz : HasFDerivAt (cubicAnalyticEquation A b) (0 : AmbientModel →L[ℂ] ℂ) (e x) := hD.congr_of_eventuallyEq he
  exact ⟨by simpa only [h₀,mul_zero] using cubicAnalyticEquation_overlap A a b x hx, hz.fderiv⟩

/-- In any chart containing a point of the projective bundle, the local
homogeneous value and gradient equations characterize the projective
Jacobian locus of the actual cubic. -/
theorem cubicProjectiveJacobian_single_chart
    (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (x : AmbientModel) :
    ambientChartParametrization a x ∈ cubicProjectiveJacobianLocus A ↔
      let v := dehomogenizedLift a.2 (modelToPatch a.2 x)
      eval v (cubicAnalyticChartPolynomial A a.1) = 0 ∧
      ∀ j, eval v (pderiv j (cubicAnalyticChartPolynomial A a.1)) = 0 := by
  let z := ambientChartParametrization a x
  have hx : x ∈ (ambientAnalyticChart a).target := by rw [ambientAnalyticChart_target]; trivial
  have hz : z ∈ (ambientAnalyticChart a).source := by
    rw [ambientAnalyticChart_source]
    exact mem_range_self x
  have hZ : ambientAnalyticChart a z = x := by
    change ambientAnalyticChart a (ambientChartParametrization a x) = x
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv hx
  change z ∈ cubicProjectiveJacobianLocus A ↔ _
  rw [mem_cubicProjectiveJacobianLocus]
  constructor
  · intro h
    simpa only [hZ] using h a hz
  · rintro ⟨h₀,hD⟩ b hb
    have ht : x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart b)).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx,by rwa [Set.mem_preimage, ambientAnalyticChart_symm_apply]⟩
    have h₁ : cubicAnalyticEquation A a x = 0 := h₀
    obtain ⟨hy,hDy⟩ := cubic_critical_transitions A a b x ht h₁
      ((cubicAnalyticEquation_fderiv_zero_iff A a x h₁).mpr hD)
    rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply] at hy hDy
    exact ⟨hy,(cubicAnalyticEquation_fderiv_zero_iff A b (ambientAnalyticChart b z) hy).mp hDy⟩

/-- The two prescribed moving sections are points of the global
projective Jacobian locus. -/
theorem movingSectionAmbientPoint_mem_projectiveJacobian (P : PlaneRows ℂ) (lambdaValue : ℂ)
    (hP : P.entries 0 2 ≠ 0) (hA : (coefficients P lambdaValue).a5Base ≠ 0) (j : Fin 2) :
    movingSectionAmbientPoint P lambdaValue j ∈ cubicProjectiveJacobianLocus (coefficients P lambdaValue) := by
  let A := coefficients P lambdaValue
  let x := movingSectionChart P lambdaValue j 0
  let F := cubicAnalyticEquation A finiteEChart
  let p := unframedMovingEquation P lambdaValue j
  have hG := original_gradient_zero_at_origin P lambdaValue hP hA j
  have h₀ : F x = 0 := (cubicAnalyticEquation_on_movingSectionChart P lambdaValue j 0).trans hG.1
  let c := actualFramedCenter P lambdaValue j
  let e := witnessAffineToAmbientModel
  let φ (y : AmbientModel) := e.symm y - c
  have hφ (y : AmbientModel) : movingSectionChart P lambdaValue j (φ y) = y := by
    change e (c + (e.symm y - c)) = y
    rw [show c + (e.symm y - c) = e.symm y by abel, e.apply_symm_apply]
  have hφ₀ : φ x = 0 := by
    change e.symm (e (c + 0)) - c = 0
    rw [e.symm_apply_apply, add_zero, sub_self]
  have hdiff : HasFDerivAt φ e.symm.toContinuousLinearMap x :=
    e.symm.toContinuousLinearMap.hasFDerivAt.sub_const c
  have hd : HasFDerivAt (fun y => eval y p) (0 : Coordinates 5 →L[ℂ] ℂ) (φ x) := by
    rw [hφ₀]
    exact eval_hasFDerivAt_zero_of_partials p 0 hG.2
  have hEq : (fun y => eval (φ y) p) = F := by
    funext y
    rw [← cubicAnalyticEquation_on_movingSectionChart P lambdaValue j (φ y), hφ]
  have hD : fderiv ℂ F x = 0 := by
    simpa only [Function.comp_def, hEq, ContinuousLinearMap.zero_comp] using (hd.comp x hdiff).fderiv
  exact (cubicProjectiveJacobian_single_chart A finiteEChart x).mpr ⟨h₀,
    (cubicAnalyticEquation_fderiv_zero_iff A finiteEChart x h₀).mp hD⟩

#print axioms cubicProjectiveJacobian_single_chart
#print axioms movingSectionAmbientPoint_mem_projectiveJacobian

end

end MumfordUpstream.CubicAmbientTopology
