import MumfordUpstream.CubicProjectiveCoefficientFamily

/-! The homogeneous Jacobian condition controls the regular locus in the
actual projective cubic charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients LinearCoefficients)
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

/-- Euler's identity in the five homogeneous fibre coordinates. -/
theorem cubicAnalyticChartPolynomial_fibreEuler (A : CubicCoefficients ℂ) (b : Bool) (v : Fin 6 → ℂ) :
    ∑ j : Fin 5, v j.succ * eval v (pderiv j.succ (cubicAnalyticChartPolynomial A b)) =
      3 * eval v (cubicAnalyticChartPolynomial A b) := by
  cases b <;> simp [cubicAnalyticChartPolynomial, Mumford.CubicDivisorTransition.finiteEquation,
    Mumford.CubicDivisorTransition.infinityEquation, Mumford.CubicDivisorTransition.finiteLinear,
    Mumford.CubicDivisorTransition.infinityLinear, CubicCoefficients.map, LinearCoefficients.map,
    Fin.sum_univ_succ, smul_eq_mul] <;> ring

/-- The actual chart equation is a local normal coordinate outside the
projective Jacobian locus. -/
theorem cubic_localEquationChart_of_not_projectiveJacobian (A : CubicCoefficients ℂ) {z : CompactAmbient}
    (hz : z ∈ cubicAnalyticLocus A) (hj : z ∉ cubicProjectiveJacobianLocus A) :
    ∃ (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
      (e : OpenPartialHomeomorph (ProjectivePatchIndex p → ℂ) (ProjectivePatchIndex p → ℂ)),
      projectivePatchMap b p u = z ∧ u ∈ e.source ∧
      ∀ y, e y i = eval (dehomogenizedLift p y) (cubicAnalyticChartPolynomial A b) := by
  classical
  have hChart : ∃ a, z ∈ (ambientAnalyticChart a).source ∧
      ¬∀ j, eval (dehomogenizedLift a.2 (modelToPatch a.2 (ambientAnalyticChart a z))) (pderiv j (cubicAnalyticChartPolynomial A a.1)) = 0 := by
    by_contra hNo
    apply hj
    apply (mem_cubicProjectiveJacobianLocus A z).mpr
    intro a ha
    exact ⟨hz a ha, by by_contra h; exact hNo ⟨a,ha,h⟩⟩
  obtain ⟨⟨b,p⟩,ha,hreg⟩ := hChart
  let a : AmbientChartIndex := (b,p)
  let x := ambientAnalyticChart a z
  let u := modelToPatch p x
  let F := cubicAnalyticChartPolynomial A b
  have hP : projectivePatchMap b p u = z := by
    change ambientChartParametrization a (ambientAnalyticChart a z) = z
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).left_inv ha
  have hz₀ : eval (dehomogenizedLift p u) F = 0 := hz a ha
  have hEuler := cubicAnalyticChartPolynomial_fibreEuler A b (dehomogenizedLift p u)
  rw [show cubicAnalyticChartPolynomial A b = F from rfl, hz₀, mul_zero] at hEuler
  obtain ⟨i,e,he,heval⟩ := dehomogenizedPolynomial_localNormalForm p F u hEuler hreg
  exact ⟨b,p,u,i,e,hP,he,heval⟩

theorem projectivePatchMap_mem_cubicAnalyticLocus_iff (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (y : ProjectivePatchIndex p → ℂ) :
    projectivePatchMap b p y ∈ cubicAnalyticLocus A ↔
      eval (dehomogenizedLift p y) (cubicAnalyticChartPolynomial A b) = 0 := by
  have h := cubicAnalyticLocus_chart A (b,p) ((modelToPatch p).symm y)
  simpa only [ambientChartParametrization, cubicAnalyticEquation,
    ContinuousLinearEquiv.apply_symm_apply] using h

/-- A regular point is locally a coordinate hyperplane. -/
theorem cubic_localNormalForm_of_not_projectiveJacobian (A : CubicCoefficients ℂ) {z : CompactAmbient}
    (hz : z ∈ cubicAnalyticLocus A) (hj : z ∉ cubicProjectiveJacobianLocus A) :
    ∃ (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
      (e : OpenPartialHomeomorph (ProjectivePatchIndex p → ℂ) (ProjectivePatchIndex p → ℂ)),
      projectivePatchMap b p u = z ∧ u ∈ e.source ∧
      ∀ y, projectivePatchMap b p y ∈ cubicAnalyticLocus A ↔ e y i = 0 := by
  obtain ⟨b,p,u,i,e,hu,he,hEq⟩ := cubic_localEquationChart_of_not_projectiveJacobian A hz hj
  exact ⟨b,p,u,i,e,hu,he,fun y => (projectivePatchMap_mem_cubicAnalyticLocus_iff A b p y).trans (by rw [hEq])⟩

#print axioms cubic_localEquationChart_of_not_projectiveJacobian
#print axioms cubic_localNormalForm_of_not_projectiveJacobian

end

end MumfordUpstream.CubicAmbientTopology
