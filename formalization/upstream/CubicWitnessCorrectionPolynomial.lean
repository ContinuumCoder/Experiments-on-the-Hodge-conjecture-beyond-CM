import MumfordUpstream.CubicPolynomialChartJacobian
import MumfordUpstream.CubicWitnessAllAxisStalks

/-! The exact polynomial chart from the corrected witness equation to
the translated finite-section coordinates. -/

namespace MumfordUpstream.CubicAnalyticJets

open Matrix Metric MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicFacetPoleResidues
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 1500000

private def correctionCoordinates (D : Fin 4 → BranchPolynomial ℂ) :
    Fin 5 → MvPolynomial (Fin 5) ℂ :=
  Fin.lastCases (X (Fin.last 4)) (fun i => X i.castSucc + rename Fin.castSucc (D i))

private theorem correctionCoordinates_eval (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    polynomialChart (correctionCoordinates D) x = correctionFive D x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change eval x (correctionCoordinates D (Fin.last 4)) = correctionFive D x (Fin.last 4)
    rw [correctionCoordinates,Fin.lastCases_last,eval_X,correctionFive_last]
  · simp [polynomialChart,correctionCoordinates,correctionFive_castSucc,analyticCorrection,eval_rename]
    rfl

private def linearPolynomials (L : Coordinates 5 →L[ℂ] Coordinates 5)
    (P : Fin 5 → MvPolynomial (Fin 5) ℂ) (i : Fin 5) : MvPolynomial (Fin 5) ℂ :=
  ∑ j, C (L (Pi.single j 1) i) * P j

private theorem linearPolynomials_eval (L : Coordinates 5 →L[ℂ] Coordinates 5)
    (P : Fin 5 → MvPolynomial (Fin 5) ℂ) (x : Coordinates 5) :
    polynomialChart (linearPolynomials L P) x = L (polynomialChart P x) := by
  have hl (v : Coordinates 5) : (∑ j : Fin 5, v j • Pi.single j (1 : ℂ)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  let v := polynomialChart P x
  funext i
  change eval x (∑ j, C (L (Pi.single j 1) i)*P j) = L v i
  rw [map_sum, ← hl v, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,eval_C,map_smul,Pi.smul_apply,smul_eq_mul]
  change L (Pi.single j 1) i * v j = v j * L (Pi.single j 1) i
  exact mul_comm _ _

variable (P : PlaneRows ℂ) (lam : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lam).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lam h₀ h₁ hA sectionFrameDeterminant ≠ 0)

/-- The actual inverse linear frame composed with the prescribed
quadratic correction, leaving the translated center at the origin. -/
def correctedFiniteCoordinates (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    Fin 5 → MvPolynomial (Fin 5) ℂ :=
  linearPolynomials (movingFrameEquiv P lam h₀ h₁ hA hdet j).toContinuousLinearMap (correctionCoordinates D)

theorem correctedFiniteCoordinates_eval (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (x : Coordinates 5) :
    polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) x =
      movingFrameEquiv P lam h₀ h₁ hA hdet j (correctionFive D x) := by
  rw [correctedFiniteCoordinates,linearPolynomials_eval,correctionCoordinates_eval]
  rfl

theorem correctedFiniteCoordinates_zero (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) 0 = 0 := by
  rw [correctedFiniteCoordinates_eval,correctionFive_zero D hD,map_zero]

theorem correctedFiniteCoordinates_hasFDerivAt (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    HasFDerivAt (polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D))
      (movingFrameEquiv P lam h₀ h₁ hA hdet j).toContinuousLinearMap 0 := by
  rw [funext (correctedFiniteCoordinates_eval P lam h₀ h₁ hA hdet j D)]
  let L := (movingFrameEquiv P lam h₀ h₁ hA hdet j).toContinuousLinearMap
  have h := (L.hasFDerivAt (x := correctionFive D 0)).comp (0 : Coordinates 5)
    (correctionFive_hasFDerivAt D hD)
  have hI : ((ContinuousLinearEquiv.refl ℂ (Coordinates 5)) : Coordinates 5 →L[ℂ] Coordinates 5) =
      ContinuousLinearMap.id ℂ (Coordinates 5) := rfl
  rw [hI,ContinuousLinearMap.comp_id] at h
  exact h

/-- Reorder the five polynomial coordinates as the original branch
variables followed by the covering variable. -/
def correctedCoordinateToNewton : Fin 5 → NewtonVariable := ![.p,.q,.r,.t,.z]

theorem correctedCoordinateToNewton_injective : Function.Injective correctedCoordinateToNewton := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem correctedCoordinateToNewton_castSucc (i : Fin 4) :
    correctedCoordinateToNewton i.castSucc = branchToNewton i := by
  fin_cases i <;> rfl

theorem correctedFiniteCoordinates_eval_newton (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (x : NewtonVariable → ℂ) :
    polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) (x ∘ correctedCoordinateToNewton) =
      movingSphereTubeChart P lam h₀ h₁ hA hdet j D x := by
  rw [correctedFiniteCoordinates_eval]
  apply congrArg (fun y => movingFrameEquiv P lam h₀ h₁ hA hdet j (correctionFive D y))
  funext i
  fin_cases i <;> rfl

/-- The normalized chart numerator includes the polynomial determinant
of the correction and frame. -/
def correctedFinitePoleNumerator (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (N : MvPolynomial (Fin 5) ℂ) : MvPolynomial NewtonVariable ℂ :=
  rename correctedCoordinateToNewton
    (polynomialChartPullbackNumerator (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D) N)

theorem correctedFinitePoleNumerator_eval (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ)
    (N : MvPolynomial (Fin 5) ℂ) (x : NewtonVariable → ℂ) :
    eval x (correctedFinitePoleNumerator P lam h₀ h₁ hA hdet j D N) =
      eval (movingSphereTubeChart P lam h₀ h₁ hA hdet j D x) N *
      (Matrix.of fun i k => fderiv ℂ (polynomialChart (correctedFiniteCoordinates P lam h₀ h₁ hA hdet j D))
        (x ∘ correctedCoordinateToNewton) (Pi.single k 1) i).det := by
  rw [correctedFinitePoleNumerator,eval_rename,polynomialChartPullbackNumerator_eval,
    correctedFiniteCoordinates_eval_newton]

#print axioms correctedFiniteCoordinates_hasFDerivAt
#print axioms correctedFinitePoleNumerator_eval

end
end MumfordUpstream.CubicAnalyticJets
