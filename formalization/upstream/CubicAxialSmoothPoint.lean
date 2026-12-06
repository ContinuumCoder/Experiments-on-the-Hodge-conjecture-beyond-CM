import MumfordUpstream.CubicProjectiveRegularChart

/-! The z-pivot of the compact cubic is a smooth point for every value of
the coefficient parameter. It gives a uniform center for local charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Set
open Mumford.Cubic Mumford.CubicDivisorTransition
open MumfordUpstream.CubicRelativePurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The point over zero in the finite base chart with fibre coordinates
`[0:0:0:0:1]`. -/
def cubicAxialSmoothPoint : CompactAmbient :=
  projectivePatchMap false (4 : Fin 5) 0

abbrev cubicAxialPatch := ProjectivePatchIndex (4 : Fin 5)
abbrev cubicAxialE : cubicAxialPatch := ⟨1,by decide⟩

private theorem axial_eval (A : CubicCoefficients ℂ) :
    eval (dehomogenizedLift (4 : Fin 5) 0) (cubicAnalyticChartPolynomial A false) = 0 := by
  simp [cubicAnalyticChartPolynomial,finiteEquation,finiteLinear,dehomogenizedLift]

/-- In the z-pivot, the partial derivative with respect to e is one at
the common point. All other terms are products of three vanishing
linear fibre terms. -/
theorem cubicAxial_e_partial (A : CubicCoefficients ℂ) :
    eval (dehomogenizedLift (4 : Fin 5) 0) (pderiv 1 (cubicAnalyticChartPolynomial A false)) = 1 := by
  simp [cubicAnalyticChartPolynomial,finiteEquation,finiteLinear,dehomogenizedLift,pderiv_X]

/-- The derivative on the actual affine chart has the same normal coordinate. -/
theorem cubicAxial_e_fderiv (A : CubicCoefficients ℂ) :
    fderiv ℂ (fun y : cubicAxialPatch → ℂ =>
      eval (dehomogenizedLift 4 y) (cubicAnalyticChartPolynomial A false)) 0
      (Pi.single cubicAxialE 1) = 1 := by
  let D : (cubicAxialPatch → ℂ) →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.pi fun j : Fin 6 =>
    if h : j = (4 : Fin 5).succ then 0 else ContinuousLinearMap.proj ⟨j,h⟩
  let p := cubicAnalyticChartPolynomial A false
  have hForm : dehomogenizedLift (4 : Fin 5) = fun y => D y + Pi.single (5 : Fin 6) 1 := by
    funext y j
    by_cases hj : j = 5 <;> simp [D,dehomogenizedLift,hj,show (4 : Fin 5).succ = 5 by decide]
  have hD : HasStrictFDerivAt (dehomogenizedLift (4 : Fin 5)) D 0 := by
    rw [hForm]
    exact D.hasStrictFDerivAt.add_const _
  have hDir : D (Pi.single cubicAxialE 1) = Pi.single (1 : Fin 6) 1 := by
    funext j
    by_cases hj : j = 5 <;>
      simp [D,hj,Pi.single_apply,Subtype.ext_iff,show (4 : Fin 5).succ = 5 by decide]
  obtain ⟨L,hL,hLi⟩ := exists_strictDerivative_eval p (dehomogenizedLift 4 0)
  have h := congrArg (fun L : (cubicAxialPatch → ℂ) →L[ℂ] ℂ => L (Pi.single cubicAxialE 1))
    (hL.comp 0 hD).hasFDerivAt.fderiv
  refine h.trans ?_
  rw [ContinuousLinearMap.comp_apply,hDir,hLi]
  exact cubicAxial_e_partial A

theorem cubicAxialSmoothPoint_mem (A : CubicCoefficients ℂ) :
    cubicAxialSmoothPoint ∈ cubicAnalyticLocus A :=
  (projectivePatchMap_mem_cubicAnalyticLocus_iff A false 4 0).mpr (axial_eval A)

theorem cubicAxialSmoothPoint_not_mem_jacobian (A : CubicCoefficients ℂ) :
    cubicAxialSmoothPoint ∉ cubicProjectiveJacobianLocus A := by
  let j : AmbientChartIndex := (false,4)
  let v := (modelToPatch j.2).symm (0 : ProjectivePatchIndex j.2 → ℂ)
  have hV : v ∈ (ambientAnalyticChart j).target := by rw [ambientAnalyticChart_target]; trivial
  have he : (ambientAnalyticChart j).symm v = cubicAxialSmoothPoint := by
    rw [ambientAnalyticChart_symm_apply]
    change projectivePatchMap j.1 j.2 (modelToPatch j.2 v) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hS : cubicAxialSmoothPoint ∈ (ambientAnalyticChart j).source :=
    he ▸ (ambientAnalyticChart j).map_target hV
  have hC : ambientAnalyticChart j cubicAxialSmoothPoint = v :=
    he ▸ (ambientAnalyticChart j).right_inv hV
  intro h
  have h' := ((mem_cubicProjectiveJacobianLocus A cubicAxialSmoothPoint).mp h j hS).2 1
  rw [hC,ContinuousLinearEquiv.apply_symm_apply] at h'
  exact one_ne_zero ((cubicAxial_e_partial A).symm.trans h')

#print axioms cubicAxial_e_partial
#print axioms cubicAxial_e_fderiv
#print axioms cubicAxialSmoothPoint_not_mem_jacobian

end
end MumfordUpstream.CubicAmbientTopology
