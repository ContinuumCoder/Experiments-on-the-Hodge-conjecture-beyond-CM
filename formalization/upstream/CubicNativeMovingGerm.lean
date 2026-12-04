import MumfordUpstream.CubicNewtonAnalyticGerm

/-! The verified moving Newton form starts from the analytic germ of the
finite equation in its original translated coordinates. -/

namespace MumfordUpstream.CubicAnalyticJets

open Filter MvPolynomial Matrix
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Topology

noncomputable section

private def coordinatesOfMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) : Coordinates 5 →L[ℂ] Coordinates 5 :=
  ContinuousLinearMap.pi (Fin.lastCases
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (Fin.last 4))
    (fun j => ∑ i, M j i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i.castSucc))

@[simp] private theorem coordinatesOfMatrix_last (M : Matrix (Fin 4) (Fin 4) ℂ) (x : Coordinates 5) :
    coordinatesOfMatrix M x (Fin.last 4) = x (Fin.last 4) := by
  simp only [coordinatesOfMatrix, ContinuousLinearMap.pi_apply, Fin.lastCases_last, ContinuousLinearMap.proj_apply]

@[simp] private theorem coordinatesOfMatrix_castSucc (M : Matrix (Fin 4) (Fin 4) ℂ) (x : Coordinates 5) (j : Fin 4) :
    coordinatesOfMatrix M x j.castSucc = M.mulVec (fun i => x i.castSucc) j := by
  simp [coordinatesOfMatrix, Matrix.mulVec, dotProduct, smul_eq_mul]

private theorem coordinatesOfMatrix_inverse (M N : Matrix (Fin 4) (Fin 4) ℂ)
    (hMN : M * N = 1) (x : Coordinates 5) : coordinatesOfMatrix M (coordinatesOfMatrix N x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coordinatesOfMatrix_last]
  · simp only [coordinatesOfMatrix_castSucc, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)
  (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
  (hA : (coefficients P lambdaValue).a5Base ≠ 0)
  (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)

private def frameMatrix (j : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (chartFrame j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)

private def inverseFrameMatrix (j : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (chartFrameInverse j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)

private theorem frameMatrix_mul_inverse (j : Fin 2) :
    frameMatrix P lambdaValue h₀ h₁ hA hdet j * inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j = 1 := by
  rw [frameMatrix, inverseFrameMatrix, ← Matrix.map_mul, chartFrame_mul_inverse]
  simp

private theorem inverseFrameMatrix_mul_frame (j : Fin 2) :
    inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j * frameMatrix P lambdaValue h₀ h₁ hA hdet j = 1 := by
  rw [frameMatrix, inverseFrameMatrix, ← Matrix.map_mul, chartFrameInverse_mul]
  simp

/-- The inverse linear frame used on the actual chart, keeping `z` fixed. -/
def movingFrameEquiv (j : Fin 2) : Coordinates 5 ≃L[ℂ] Coordinates 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { __ := (coordinatesOfMatrix (inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j)).toLinearMap
      invFun := coordinatesOfMatrix (frameMatrix P lambdaValue h₀ h₁ hA hdet j)
      left_inv := coordinatesOfMatrix_inverse _ _ (frameMatrix_mul_inverse P lambdaValue h₀ h₁ hA hdet j)
      right_inv := coordinatesOfMatrix_inverse _ _ (inverseFrameMatrix_mul_frame P lambdaValue h₀ h₁ hA hdet j) }

theorem movingFrameEquiv_castSucc (j : Fin 2) (x : Coordinates 5) (i : Fin 4) :
    movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j x i.castSucc =
      ((chartFrameInverse j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)).mulVec
        (fun m => x m.castSucc) i :=
  coordinatesOfMatrix_castSucc _ x i

theorem movingFrameEquiv_last (j : Fin 2) (x : Coordinates 5) :
    movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j x (Fin.last 4) = x (Fin.last 4) :=
  coordinatesOfMatrix_last _ x

/-- The inverse map acts by the actual frame matrix on the branch coordinates. -/
theorem movingFrameEquiv_symm_castSucc (j : Fin 2) (x : Coordinates 5) (i : Fin 4) :
    (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).symm x i.castSucc =
      ((chartFrame j).map (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet)).mulVec
        (fun m => x m.castSucc) i :=
  coordinatesOfMatrix_castSucc _ x i

/-- The inverse linear frame leaves the covering coordinate fixed. -/
theorem movingFrameEquiv_symm_last (j : Fin 2) (x : Coordinates 5) :
    (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).symm x (Fin.last 4) = x (Fin.last 4) :=
  coordinatesOfMatrix_last _ x

/-- The actual finite equation of the original chart after translation to
the specified singular point. -/
def unframedMovingEquation (j : Fin 2) : MvPolynomial (Fin 5) ℂ :=
  let l (i : Fin 5) := C (actualFramedCenter P lambdaValue j i) + X i
  finiteEquation ((coefficients P lambdaValue).map C) (l 0) 1 (l 1) (l 2) (l 3) (X (Fin.last 4))

def unframedMovingChartGerm (j : Fin 2) : OriginGerm 5 := polynomialGerm 5 (unframedMovingEquation P lambdaValue j)

private theorem movingFrame_differentiable (j : Fin 2) :
    Differentiable ℂ (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).toEquiv :=
  (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).differentiable

private theorem movingFrame_symm_differentiable (j : Fin 2) :
    Differentiable ℂ (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).toEquiv.symm :=
  (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).symm.differentiable

/-- The native isomorphism on holomorphic germs, in the direction that
pulls the original finite equation back to the framed chart. -/
def movingFrameGermPullback (j : Fin 2) : OriginGerm 5 ≃+* OriginGerm 5 :=
  let L := movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j
  (GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt L.toEquiv
    (movingFrame_differentiable P lambdaValue h₀ h₁ hA hdet j)
    (movingFrame_symm_differentiable P lambdaValue h₀ h₁ hA hdet j)
    0 0 (map_zero L)).symm

@[simp] theorem movingFrameGermPullback_coveringCoordinate (j : Fin 2) :
    movingFrameGermPullback P lambdaValue h₀ h₁ hA hdet j (coordinate 5 (Fin.last 4)) =
      coordinate 5 (Fin.last 4) := by
  apply Subtype.ext
  rw [movingFrameGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val]
  change ((fun x => coordinatesOfMatrix (inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j) x (Fin.last 4)) :
    Germ (𝓝 (0 : Coordinates 5)) ℂ) = ((fun x : Coordinates 5 => x (Fin.last 4)) : Germ (𝓝 (0 : Coordinates 5)) ℂ)
  exact congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
    (funext (coordinatesOfMatrix_last _))

private theorem map_coefficients_eval {n : ℕ} (A : CubicCoefficients ℂ) (x : Fin n → ℂ) : (A.map C).map (eval x) = A := by
  cases A
  simp [CubicCoefficients.map, LinearCoefficients.map]

private theorem equationInFrame_eval (A : CubicCoefficients ℂ) (p : Fin 5 → ℂ)
    (v : Fin 4 → Fin 5 → ℂ) (w : Fin 4 → ℂ) :
    eval w (equationInFrame A p v) =
      let l (j : Fin 5) := p j + ∑ i, v i j * w i
      finiteEquation A (l 0) 1 (l 1) (l 2) (l 3) (l 4) := by
  rw [equationInFrame_eq_finiteEquation, map_finiteEquation, map_coefficients_eval]
  simp

/-- The original polynomial equation pulls back to the framed equation
at every point of the affine coordinates. -/
theorem unframedMovingEquation_eval_frame (j : Fin 2) (x : Coordinates 5) :
    eval (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j x) (unframedMovingEquation P lambdaValue j) =
      eval x (X (Fin.last 4) ^ 2 + rename Fin.castSucc
        (actualFramedBranchEquation P lambdaValue h₀ h₁ hA hdet j)) := by
  change eval (coordinatesOfMatrix (inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j) x)
      (unframedMovingEquation P lambdaValue j) = _
  rw [unframedMovingEquation, map_finiteEquation, map_coefficients_eval]
  simp only [map_add, eval_C, eval_X, map_one, eval_rename, map_pow, actualFramedBranchEquation]
  rw [equationInFrame_eval]
  let w : Fin 4 → ℂ := fun i => x i.castSucc
  let v := branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j w)
  have hv := congrFun (actualFramedAxis_sum P lambdaValue h₀ h₁ hA hdet j w)
  have h (i : Fin 4) : coordinatesOfMatrix (inverseFrameMatrix P lambdaValue h₀ h₁ hA hdet j) x i.castSucc = v i.castSucc := by
    rw [coordinatesOfMatrix_castSucc]
    fin_cases i <;> rfl
  change finiteEquation _ (_ + (coordinatesOfMatrix _ x) (0 : Fin 4).castSucc) 1
    (_ + (coordinatesOfMatrix _ x) (1 : Fin 4).castSucc) (_ + (coordinatesOfMatrix _ x) (2 : Fin 4).castSucc)
    (_ + (coordinatesOfMatrix _ x) (3 : Fin 4).castSucc) ((coordinatesOfMatrix _ x) (Fin.last 4)) = _
  rw [h 0, h 1, h 2, h 3, coordinatesOfMatrix_last]
  rw [show x ∘ Fin.castSucc = w from rfl]
  dsimp only
  rw [hv 0, hv 1, hv 2, hv 3, hv 4]
  have hp : actualFramedCenter P lambdaValue j 4 = 0 := by
    fin_cases j <;> rfl
  rw [hp, show branchDirection (branchTangentInFrame P lambdaValue h₀ h₁ hA hdet j w) 4 = 0 from rfl, add_zero]
  simp only [show (0 : Fin 4).castSucc = 0 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
    show (2 : Fin 4).castSucc = 2 from rfl, show (3 : Fin 4).castSucc = 3 from rfl, v]
  unfold finiteEquation
  ring

theorem unframedMovingChartGerm_pullback (j : Fin 2) :
    movingFrameGermPullback P lambdaValue h₀ h₁ hA hdet j (unframedMovingChartGerm P lambdaValue j) =
      framedChartGerm P lambdaValue h₀ h₁ hA hdet j := by
  apply Subtype.ext
  rw [movingFrameGermPullback, GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val
    (movingFrameEquiv P lambdaValue h₀ h₁ hA hdet j).toEquiv
    (movingFrame_differentiable P lambdaValue h₀ h₁ hA hdet j)
    (movingFrame_symm_differentiable P lambdaValue h₀ h₁ hA hdet j),
    unframedMovingChartGerm, framedChartGerm, polynomialGerm_germ, polynomialGerm_germ]
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall (unframedMovingEquation_eval_frame P lambdaValue h₀ h₁ hA hdet j)

#print axioms unframedMovingEquation_eval_frame
#print axioms unframedMovingChartGerm_pullback

end

end MumfordUpstream.CubicAnalyticJets
