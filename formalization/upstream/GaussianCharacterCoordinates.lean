import MumfordUpstream.GaussianCompactCubicChart

/-! Closed-point coordinates and actual characters of the Gaussian and
square-root charts. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial
open Mumford.Cubic
open Mumford.GaussianInvariantField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option maxHeartbeats 400000

variable (p : IncidenceIndex → ℂ)

private abbrev B := WeierstrassOpenRing p
private abbrev A := OrderedAffineRing p
private abbrev coord (χ : affineComplexPoints (B p)) (i : Fin 5) :=
  χ (openBase p (MvPolynomial.X i))

private theorem characterPoint_cubic (χ : affineComplexPoints (B p)) :
    (characterPoint p χ).val.cubic =
      X ^ 3 - C (coord p χ 0) * X ^ 2 + C (coord p χ 1) * X - C (coord p χ 2) := rfl

theorem characterPoint_cubic_coefficients (χ : affineComplexPoints (B p)) :
    (characterPoint p χ).val.cubic.coeff 2 = -coord p χ 0 ∧
      (characterPoint p χ).val.cubic.coeff 1 = coord p χ 1 ∧
      (characterPoint p χ).val.cubic.coeff 0 = -coord p χ 2 := by
  rw [characterPoint_cubic]
  simp [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]

/-- The specified monic cubic, base coordinate, and Weierstrass pair
are faithful coordinates for an actual character. -/
theorem characterPoint_injective : Function.Injective (characterPoint p) := by
  intro χ η he
  have hf := congrArg (fun w : BranchFreeWeierstrass p => w.val.cubic) he
  obtain ⟨ha₀, ha₁, ha₂⟩ := characterPoint_cubic_coefficients p χ
  obtain ⟨hb₀, hb₁, hb₂⟩ := characterPoint_cubic_coefficients p η
  apply targetCharacter_ext p
  · intro j
    change coord p χ j = coord p η j
    fin_cases j
    · exact neg_injective (ha₀.symm.trans ((congrArg (fun F : ℂ[X] => F.coeff 2) hf).trans hb₀))
    · exact ha₁.symm.trans ((congrArg (fun F : ℂ[X] => F.coeff 1) hf).trans hb₁)
    · exact neg_injective (ha₂.symm.trans ((congrArg (fun F : ℂ[X] => F.coeff 0) hf).trans hb₂))
    · exact congrArg (fun w : BranchFreeWeierstrass p => w.val.s) he
    · exact congrArg (fun w : BranchFreeWeierstrass p => w.val.x) he
  · exact congrArg (fun w : BranchFreeWeierstrass p => w.val.y) he

private theorem characterPoint_comp (χ : affineComplexPoints (A p)) :
    characterPoint p (χ.comp (weierstrassOpenMapAlgHom p)) =
      toBranchFreeWeierstrass (orderedPointOfCharacter p χ) := by
  let a := orderedPointOfCharacter p χ
  let η := χ.comp (weierstrassOpenMapAlgHom p)
  have h := eval_baseCoordinates p χ
  apply Subtype.ext
  apply WeierstrassPoint.ext
  · rw [characterPoint_cubic]
    change _ = orderedCubic (orderedParameter a)
    rw [cubic_eq_formula]
    have h₀ := congrFun h (0 : Fin 5)
    have h₁ := congrFun h (1 : Fin 5)
    have h₂ := congrFun h (2 : Fin 5)
    change coord p η 0 = cubicSum (orderedParameter a) at h₀
    change coord p η 1 = cubicPairSum (orderedParameter a) at h₁
    change coord p η 2 = cubicProduct (orderedParameter a) at h₂
    rw [h₀, h₁, h₂]
  · exact congrFun h (3 : Fin 5)
  · exact congrFun h (4 : Fin 5)
  · rw [characterPoint_y, AlgHom.comp_apply, weierstrassOpenMap_root]
    exact eval_y p χ

/-- Every point with the specified branch-free affine coordinates is
an actual character of the Gaussian coordinate ring. -/
theorem characterPoint_surjective : Function.Surjective (characterPoint p) := by
  intro w
  obtain ⟨a, ha⟩ := toBranchFreeWeierstrass_surjective w
  obtain ⟨χ, hχ⟩ := orderedPointOfCharacter_surjective p a
  refine ⟨χ.comp (weierstrassOpenMapAlgHom p), ?_⟩
  rw [characterPoint_comp, hχ]
  exact ha

/-- Evaluation at a square root of the parameter lifts each Gaussian
character to an actual character of the finite étale chart. -/
def liftSquareRootCharacter (χ : affineComplexPoints (B p)) (r : ℂ)
    (h : r ^ 2 = χ (weierstrassParameterUnit p)) : rootChar p :=
  AdjoinRoot.liftAlgHom (gaussianSqrtPolynomial p) χ r (by
    unfold gaussianSqrtPolynomial
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact h)

theorem liftSquareRootCharacter_root (χ : affineComplexPoints (B p)) (r : ℂ)
    (h : r ^ 2 = χ (weierstrassParameterUnit p)) :
    chosenRoot p (liftSquareRootCharacter p χ r h) = r :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem liftSquareRootCharacter_restrict (χ : affineComplexPoints (B p)) (r : ℂ)
    (h : r ^ 2 = χ (weierstrassParameterUnit p)) :
    originalChar p (liftSquareRootCharacter p χ r h) = χ := by
  apply AlgHom.ext
  intro x
  change liftSquareRootCharacter p χ r h (AdjoinRoot.of (gaussianSqrtPolynomial p) x) = χ x
  rw [liftSquareRootCharacter, AdjoinRoot.liftAlgHom_of]

#print axioms characterPoint_injective
#print axioms characterPoint_surjective
#print axioms liftSquareRootCharacter_restrict

end

end MumfordUpstream.GaussianCompactCubicChart
