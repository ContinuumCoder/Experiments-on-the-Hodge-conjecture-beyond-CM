import MumfordUpstream.CubicProjectiveCoefficientFamily
import MumfordUpstream.CubicMovingAmbientChart

/-! A projective critical point seen near a prescribed section satisfies
the affine gradient equations in that section's original coordinates. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAlgebraicAnalyticEquations

noncomputable section

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)

private def translatedHomogeneousCoordinates (j : Fin 2) (x : Coordinates 5) : Fin 6 → ℂ :=
  let a := actualFramedCenter P lambdaValue j + x
  ![a 0, 1, a 1, a 2, a 3, a 4]

private theorem movingSectionChart_homogeneousCoordinates (j : Fin 2) (x : Coordinates 5) :
    dehomogenizedLift 0 (modelToPatch 0 (movingSectionChart P lambdaValue j x)) =
      translatedHomogeneousCoordinates P lambdaValue j x := by
  change dehomogenizedLift 0 ((modelToPatch 0) ((modelToPatch 0).symm
    (witnessToFinitePatch (actualFramedCenter P lambdaValue j + x)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, witness_dehomogenizedLift]
  rfl

private theorem translatedHomogeneousCoordinates_differentiable (j : Fin 2) :
    Differentiable ℂ (translatedHomogeneousCoordinates P lambdaValue j) := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> unfold translatedHomogeneousCoordinates <;> dsimp <;> fun_prop

/-- Use the exact projective equations to obtain the affine gradient at
any point in the moving chart, without choosing a local normalization. -/
theorem movingSection_projectiveJacobian_implies_gradient (j : Fin 2) (x : Coordinates 5)
    (hx : ambientChartParametrization finiteEChart (movingSectionChart P lambdaValue j x) ∈
      cubicProjectiveJacobianLocus (coefficients P lambdaValue)) :
    ∀ i, eval x (pderiv i (unframedMovingEquation P lambdaValue j)) = 0 := by
  let a := finiteEChart
  let u := movingSectionChart P lambdaValue j x
  let z := ambientChartParametrization a u
  let F := cubicAnalyticChartPolynomial (coefficients P lambdaValue) false
  have hz : z ∈ (ambientAnalyticChart a).source := by
    rw [ambientAnalyticChart_source]
    exact mem_range_self u
  have hu : ambientAnalyticChart a z = u := by
    change ambientAnalyticChart a (ambientChartParametrization a u) = u
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv (by rw [ambientAnalyticChart_target]; trivial)
  have H := ((mem_cubicProjectiveJacobianLocus _ z).mp hx a hz).2
  rw [hu] at H
  change ∀ i, eval (dehomogenizedLift 0 (modelToPatch 0 u)) (pderiv i F) = 0 at H
  have hV := movingSectionChart_homogeneousCoordinates P lambdaValue j x
  change dehomogenizedLift 0 (modelToPatch 0 u) = translatedHomogeneousCoordinates P lambdaValue j x at hV
  rw [hV] at H
  let φ := translatedHomogeneousCoordinates P lambdaValue j
  have hzero : fderiv ℂ (fun w => eval w F) (φ x) = 0 := (fderiv_eval_eq_zero_iff F (φ x)).mpr H
  have hfun : (fun y => eval (φ y) F) = fun y => eval y (unframedMovingEquation P lambdaValue j) := by
    funext y
    have he := cubicAnalyticEquation_on_movingSectionChart P lambdaValue j y
    change eval (dehomogenizedLift 0 (modelToPatch 0 (movingSectionChart P lambdaValue j y))) F = _ at he
    rw [movingSectionChart_homogeneousCoordinates] at he
    exact he
  obtain ⟨L,hD,_⟩ := exists_strictDerivative_eval F (φ x)
  have hL : L = 0 := hD.hasFDerivAt.fderiv.symm.trans hzero
  have hd := hD.hasFDerivAt.comp x ((translatedHomogeneousCoordinates_differentiable P lambdaValue j) x).hasFDerivAt
  rw [hL, ContinuousLinearMap.zero_comp] at hd
  have hdx := hd.fderiv
  change fderiv ℂ (fun y => eval (φ y) F) x = 0 at hdx
  rw [hfun] at hdx
  exact (fderiv_eval_eq_zero_iff (unframedMovingEquation P lambdaValue j) x).mp hdx

/-- The compact witness supplies the reference inclusion in the two arbitrary
open neighborhoods used by the local no-coalescence calculation. -/
theorem eventually_cubicJacobians_near_witness
    {T : Type*} {l : Filter T} (A : T → Mumford.CubicDivisorTransition.CubicCoefficients ℂ)
    (hA : Tendsto (fun t => cubicCoefficientCoordinates (A t)) l (𝓝 (cubicCoefficientCoordinates witnessCoefficients)))
    {U : Set CompactAmbient} (hU : IsOpen U) (h₀ : witnessInclusion '' compactWitnessPoints ⊆ U) :
    ∀ᶠ t in l, cubicProjectiveJacobianLocus (A t) ⊆ U :=
  eventually_cubicJacobians_subset_of_convergentCoefficients A witnessCoefficients hA hU
    (witness_cubicProjectiveJacobianLocus_subset.trans h₀)

#print axioms movingSection_projectiveJacobian_implies_gradient
#print axioms eventually_cubicJacobians_near_witness

end

end MumfordUpstream.CubicAmbientTopology
