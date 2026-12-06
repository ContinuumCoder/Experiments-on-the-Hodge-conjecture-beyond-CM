import MumfordUpstream.CubicWitnessCorrectionPolynomial
import MumfordUpstream.CubicWitnessPoleChartCoefficient
import MumfordUpstream.CubicWitnessSphereBox
import MumfordUpstream.CubicWitnessSingularPoints
import Mathlib.LinearAlgebra.Determinant

/-! The actual chart map and its change of top-degree volume at the
two points of the ordered witness. -/

namespace MumfordUpstream.CubicAmbientTopology

open Matrix MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 3300000

private def correctedOrder : Fin 5 ≃ Fin 5 where
  toFun i := ![2,1,4,0,3] i
  invFun i := ![3,1,0,4,2] i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def correctedOrderEquiv : Coordinates 5 ≃L[ℂ] Coordinates 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x ∘ correctedOrder
      invFun := fun x => x ∘ correctedOrder.symm
      left_inv := fun x => funext fun i => congrArg x (correctedOrder.apply_symm_apply i)
      right_inv := fun x => funext fun i => congrArg x (correctedOrder.symm_apply_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem correctedOrderEquiv_apply (x : Coordinates 5) :
    correctedOrderEquiv x = sphereBoxCoordinateToNewton x ∘ correctedCoordinateToNewton := by
  funext i
  fin_cases i <;> rfl

private theorem det_coordinateMatrix (A : Coordinates 5 →L[ℂ] Coordinates 5) :
    (Matrix.of (fun i j => A (Pi.single j 1) i)).det = LinearMap.det A.toLinearMap := by
  rw [← LinearMap.det_toMatrix']
  congr 1

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

def witnessCorrectedChart (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) : Coordinates 5 → AmbientModel :=
  fun x => movingSectionChart (witnessRows ℂ) 8 j
    (movingSphereTubeChart (witnessRows ℂ) 8 h₀ h₁ hA hdet j D (sphereBoxCoordinateToNewton x))

theorem witnessCorrectedChart_eq (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    witnessCorrectedChart h₀ h₁ hA hdet j D x =
      witnessAffineToAmbientModel (actualFramedCenter (witnessRows ℂ) 8 j +
        polynomialChart (correctedFiniteCoordinates (witnessRows ℂ) 8 h₀ h₁ hA hdet j D)
          (correctedOrderEquiv x)) := by
  unfold witnessCorrectedChart movingSectionChart
  rw [correctedOrderEquiv_apply,correctedFiniteCoordinates_eval_newton]

theorem witnessCorrectedChart_contDiff (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    ContDiff ℂ ∞ (witnessCorrectedChart h₀ h₁ hA hdet j D) := by
  rw [funext (witnessCorrectedChart_eq h₀ h₁ hA hdet j D)]
  exact witnessAffineToAmbientModel.contDiff.comp (contDiff_const.add
    ((polynomialChart_contDiff _).comp correctedOrderEquiv.contDiff))

theorem witnessCorrectedChart_zero (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    witnessCorrectedChart h₀ h₁ hA hdet j D 0 = witnessAffineToAmbientModel (actualFramedCenter (witnessRows ℂ) 8 j) := by
  rw [witnessCorrectedChart_eq,map_zero,correctedFiniteCoordinates_zero _ _ _ _ _ _ _ _ hD,add_zero]

private theorem witnessAmbientEquation_on_center (j : Fin 2) (x : Coordinates 5) :
    ambientDefiningFunction finiteEChart (movingSectionChart (witnessRows ℂ) 8 j x) =
      (150 : ℂ) * eval x (unframedMovingEquation (witnessRows ℂ) 8 j) := by
  rw [← cubicAnalyticEquation_on_movingSectionChart]
  unfold movingSectionChart
  rw [ambientDefiningFunction_on_witnessAffine,cubicAnalyticEquation_on_finiteEChart]
  let y := actualFramedCenter (witnessRows ℂ) 8 j + x
  change witnessAffineEquation y = (150 : ℂ) * finiteEquation (coefficients (witnessRows ℂ) 8)
    (y 0) 1 (y 1) (y 2) (y 3) (y 4)
  norm_num [witnessAffineEquation,finiteEquation,finiteLinear,coefficients,witnessRows,uCoefficients,
    vCoefficients,a6Coefficients,jCoefficients,scaledCubicEquation]
  <;> ring

theorem witnessCorrectedChart_equation (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    ambientDefiningFunction finiteEChart (witnessCorrectedChart h₀ h₁ hA hdet j D x) =
      (150 : ℂ) * eval (sphereBoxCoordinateToNewton x)
        (X NewtonVariable.z ^ 2 + rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))) := by
  rw [witnessCorrectedChart,witnessAmbientEquation_on_center,movingSphereTubeChart_eval]

/-- The fixed, nonzero determinant factors from the initial order and
the affine coordinate basis. -/
def witnessCorrectedVolumeFactor : ℂ :=
  (LinearMap.det witnessAffineToAmbientModel.toLinearEquiv.toLinearMap) *
    LinearMap.det correctedOrderEquiv.toLinearEquiv.toLinearMap *
    (normalizedPatchFrame 0).det (Pi.basisFun ℂ (Fin 5))

theorem witnessCorrectedVolumeFactor_ne_zero : witnessCorrectedVolumeFactor ≠ 0 := by
  unfold witnessCorrectedVolumeFactor
  rw [← LinearEquiv.coe_det,← LinearEquiv.coe_det]
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    ((normalizedPatchFrame 0).isUnit_det (Pi.basisFun ℂ (Fin 5))).ne_zero

private theorem volume_apply_basis_det
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Module.Basis (Fin 5) ℂ V) (volume : V [⋀^Fin 5]→ₗ[ℂ] ℂ)
    (v : Fin 5 → V) : volume v = volume e * e.det v :=
  congrArg (fun f : V [⋀^Fin 5]→ₗ[ℂ] ℂ => f v) (volume.eq_smul_basis_det e)

theorem witnessCorrectedChart_volume (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5)
    (v : Fin 5 → Coordinates 5) :
    (normalizedPatchFrame 0).det (fun i => fderiv ℝ (witnessCorrectedChart h₀ h₁ hA hdet j D) x (v i)) =
      witnessCorrectedVolumeFactor *
        eval (sphereBoxCoordinateToNewton x ∘ correctedCoordinateToNewton) (polynomialChartJacobian
          (correctedFiniteCoordinates (witnessRows ℂ) 8 h₀ h₁ hA hdet j D)) * (Matrix.of v).det := by
  rw [← correctedOrderEquiv_apply]
  let A := correctedOrderEquiv.toContinuousLinearMap
  let B := witnessAffineToAmbientModel.toContinuousLinearMap
  let P := correctedFiniteCoordinates (witnessRows ℂ) 8 h₀ h₁ hA hdet j D
  let J := fderiv ℂ (polynomialChart P) (A x)
  let L := B.comp (J.comp A)
  let K := witnessCorrectedChart h₀ h₁ hA hdet j D
  have hP := ((polynomialChart_contDiff P).differentiable (by simp) (A x)).hasFDerivAt
  have hQ := (hP.comp x A.hasFDerivAt).const_add (actualFramedCenter (witnessRows ℂ) 8 j)
  have hK : HasFDerivAt K L x := by
    rw [show K = _ from funext (witnessCorrectedChart_eq h₀ h₁ hA hdet j D)]
    exact B.hasFDerivAt.comp x hQ
  rw [(hK.restrictScalars ℝ).fderiv]
  change (normalizedPatchFrame 0).det (L.toLinearMap ∘ v) = _
  rw [Module.Basis.det_comp,polynomialChartJacobian_eval,det_coordinateMatrix]
  have hL : L.toLinearMap = B.toLinearMap.comp (J.toLinearMap.comp A.toLinearMap) := rfl
  rw [hL,LinearMap.det_comp,LinearMap.det_comp]
  have hBasis : (normalizedPatchFrame 0).det v =
      (normalizedPatchFrame 0).det (Pi.basisFun ℂ (Fin 5)) * (Matrix.of v).det := by
    rw [← Pi.basisFun_det_apply]
    exact volume_apply_basis_det (Pi.basisFun ℂ (Fin 5)) (normalizedPatchFrame 0).det v
  rw [hBasis]
  unfold witnessCorrectedVolumeFactor
  change (LinearMap.det B.toLinearMap * (LinearMap.det J.toLinearMap * LinearMap.det A.toLinearMap)) * _ =
    (LinearMap.det B.toLinearMap * LinearMap.det A.toLinearMap * _) * LinearMap.det J.toLinearMap * _
  ring

section Moving

variable (P : PlaneRows ℂ) (lam : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0) (hA : (coefficients P lam).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The actual ordered corrected coordinates in the common finite
projective chart of a moving cubic. -/
def movingCorrectedChart (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) : Coordinates 5 → AmbientModel :=
  fun x => movingSectionChart P lam j
    (movingSphereTubeChart P lam h₀ h₁ hA hdet j D (sphereBoxCoordinateToNewton x))

theorem movingCorrectedChart_eq (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    movingCorrectedChart P lam h₀ h₁ hA hdet j D x =
      witnessAffineToAmbientModel (actualFramedCenter P lam j +
        polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) (correctedOrderEquiv x)) := by
  unfold movingCorrectedChart movingSectionChart
  rw [correctedOrderEquiv_apply,correctedFiniteCoordinates_eval_newton]

theorem movingCorrectedChart_contDiff (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    ContDiff ℂ ∞ (movingCorrectedChart P lam h₀ h₁ hA hdet j D) := by
  rw [funext (movingCorrectedChart_eq P lam h₀ h₁ hA hdet j D)]
  exact witnessAffineToAmbientModel.contDiff.comp (contDiff_const.add
    ((polynomialChart_contDiff _).comp correctedOrderEquiv.contDiff))

theorem movingCorrectedChart_zero (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    movingCorrectedChart P lam h₀ h₁ hA hdet j D 0 =
      witnessAffineToAmbientModel (actualFramedCenter P lam j) := by
  rw [movingCorrectedChart_eq,map_zero,correctedFiniteCoordinates_zero _ _ _ _ _ _ _ _ hD,add_zero]

theorem movingCorrectedChart_equation (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    cubicAnalyticEquation (coefficients P lam) finiteEChart (movingCorrectedChart P lam h₀ h₁ hA hdet j D x) =
      eval (sphereBoxCoordinateToNewton x) (X NewtonVariable.z ^ 2 + rename branchToNewton
        (branchCorrection D (actualFramedBranchEquation P lam h₀ h₁ hA hdet j))) := by
  rw [movingCorrectedChart,cubicAnalyticEquation_on_movingSectionChart,movingSphereTubeChart_eval]

/-- The change of volume under the moving finite correction has the
same nonzero fixed factor and the actual polynomial Jacobian. -/
theorem movingCorrectedChart_volume (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5)
    (v : Fin 5 → Coordinates 5) :
    (normalizedPatchFrame 0).det (fun i => fderiv ℝ (movingCorrectedChart P lam h₀ h₁ hA hdet j D) x (v i)) =
      witnessCorrectedVolumeFactor *
        eval (sphereBoxCoordinateToNewton x ∘ correctedCoordinateToNewton) (polynomialChartJacobian
          (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D)) * (Matrix.of v).det := by
  rw [← correctedOrderEquiv_apply]
  let A := correctedOrderEquiv.toContinuousLinearMap
  let B := witnessAffineToAmbientModel.toContinuousLinearMap
  let N := correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D
  let J := fderiv ℂ (polynomialChart N) (A x)
  let L := B.comp (J.comp A)
  let K := movingCorrectedChart P lam h₀ h₁ hA hdet j D
  have hP := ((polynomialChart_contDiff N).differentiable (by simp) (A x)).hasFDerivAt
  have hQ := (hP.comp x A.hasFDerivAt).const_add (actualFramedCenter P lam j)
  have hK : HasFDerivAt K L x := by
    rw [show K = _ from funext (movingCorrectedChart_eq P lam h₀ h₁ hA hdet j D)]
    exact B.hasFDerivAt.comp x hQ
  rw [(hK.restrictScalars ℝ).fderiv]
  change (normalizedPatchFrame 0).det (L.toLinearMap ∘ v) = _
  rw [Module.Basis.det_comp,polynomialChartJacobian_eval,det_coordinateMatrix]
  have hL : L.toLinearMap = B.toLinearMap.comp (J.toLinearMap.comp A.toLinearMap) := rfl
  rw [hL,LinearMap.det_comp,LinearMap.det_comp]
  have hBasis : (normalizedPatchFrame 0).det v =
      (normalizedPatchFrame 0).det (Pi.basisFun ℂ (Fin 5)) * (Matrix.of v).det := by
    rw [← Pi.basisFun_det_apply]
    exact volume_apply_basis_det (Pi.basisFun ℂ (Fin 5)) (normalizedPatchFrame 0).det v
  rw [hBasis]
  unfold witnessCorrectedVolumeFactor
  change (LinearMap.det B.toLinearMap * (LinearMap.det J.toLinearMap * LinearMap.det A.toLinearMap)) * _ =
    (LinearMap.det B.toLinearMap * LinearMap.det A.toLinearMap * _) * LinearMap.det J.toLinearMap * _
  ring

end Moving

#print axioms witnessCorrectedChart_equation
#print axioms witnessCorrectedVolumeFactor_ne_zero
#print axioms witnessCorrectedChart_volume
#print axioms movingCorrectedChart_equation
#print axioms movingCorrectedChart_volume

end
end MumfordUpstream.CubicAmbientTopology
