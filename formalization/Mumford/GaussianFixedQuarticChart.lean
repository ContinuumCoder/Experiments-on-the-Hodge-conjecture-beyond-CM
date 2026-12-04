import Mumford.GaussianFixedParameterEisenstein
import Mumford.GaussianQuarticMonicChart

/-! The quartic on the fixed original affine fibre is the standard
homogeneous incidence quartic, in the monic cubic coordinates. -/

namespace Mumford.DoubleSolid

open Mumford.Cubic Mumford.CubicPlaneConfiguration MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev A := MvPolynomial (Fin 3) ℂ

private theorem monicIncidencePolynomial_eval (z : ℂ) (a : Fin 3 → ℂ) :
    eval a (monicIncidencePolynomial z) = (monicIncidenceCubic a).eval z := by
  simp [monicIncidencePolynomial, monicIncidenceCubic, Polynomial.eval_X, Polynomial.eval_C]

/-- Restriction of the homogeneous polynomial to the affine chart
`last = 1` in the supplied linear coordinate system. -/
def quarticOnMonicChart (e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
    (F : MvPolynomial (Fin 4) ℂ) : A :=
  bind₁ (fun j => C (e (cubicCoefficientCoordinates 0 1) j) +
    ∑ k : Fin 3, C (e (cubicCoefficientCoordinates (Pi.single k 1) 0) j) * X k) F

private theorem eval_monicChartCoordinate (e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
    (a : Fin 3 → ℂ) (j : Fin 4) :
    e (cubicCoefficientCoordinates 0 1) j + ∑ k : Fin 3, e (cubicCoefficientCoordinates (Pi.single k 1) 0) j * a k =
      e (cubicCoefficientCoordinates a 1) j := by
  have h : cubicCoefficientCoordinates a 1 = cubicCoefficientCoordinates 0 1 +
      ∑ k : Fin 3, a k • cubicCoefficientCoordinates (Pi.single k 1) 0 := by
    funext i
    obtain ⟨k,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simp [cubicCoefficientCoordinates,Fin.snoc_castSucc,Finset.sum_ite_eq',mul_ite,Pi.single_apply,mul_comm]
    · change cubicCoefficientCoordinates a 1 (Fin.last 3) = cubicCoefficientCoordinates 0 1 (Fin.last 3) +
        ∑ x : Fin 3, a x * cubicCoefficientCoordinates (Pi.single x 1) 0 (Fin.last 3)
      have hLast (v : Fin 3 → ℂ) (u : ℂ) : cubicCoefficientCoordinates v u (Fin.last 3) = u := by
        unfold cubicCoefficientCoordinates
        exact Fin.snoc_last _ _
      simp only [hLast,mul_zero,Finset.sum_const_zero,add_zero]
  rw [h,map_add,map_sum]
  simp [mul_comm]

theorem quarticOnMonicChart_eval (e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ))
    (F : MvPolynomial (Fin 4) ℂ) (a : Fin 3 → ℂ) :
    eval a (quarticOnMonicChart e F) = eval (e (cubicCoefficientCoordinates a 1)) F := by
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) a (bind₁ _ F) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun w => MvPolynomial.eval₂Hom (RingHom.id ℂ) w F)
  funext i
  have hX (k : Fin 3) : (eval₂Hom (RingHom.id ℂ) a) (X k) = a k := eval₂_X _ _ _
  simp only [map_add,map_sum,map_mul,eval₂Hom_C,hX,RingHom.id_apply]
  exact eval_monicChartCoordinate e a i

theorem quarticOnMonicChart_incidence (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (u v : ℂ) :
    quarticOnMonicChart (cubicIncidenceLinearEquiv p hp) (branchQuarticPencil p u v) =
      C u * monicIncidenceProduct p Sum.inl + C v * monicIncidenceProduct p Sum.inr := by
  apply MvPolynomial.funext
  intro a
  rw [quarticOnMonicChart_eval,cubicIncidenceLinearEquiv_monic,branchQuarticPencil_monicIncidenceVector p hp]
  simp only [map_add,map_mul,map_prod,eval_C,monicIncidencePolynomial_eval]

theorem fixedGaussianQuarticRadicand (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :
    (Polynomial.aeval (C s : A)) (Polynomial.X * gaussianFixedEllipticFactor p c) =
      C (c * s * (s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
        (branchQuarticPencil p (c ^ 2 * s) (s-1)) := by
  have hEval (v : A) : (Polynomial.aeval (C s : A)) (Polynomial.C v) = v := by simp
  simp only [quarticOnMonicChart_incidence,gaussianFixedEllipticFactor,map_mul,map_sub,map_add,map_one,map_pow,
    Polynomial.aeval_X,hEval]
  ring

#print axioms quarticOnMonicChart_incidence
#print axioms fixedGaussianQuarticRadicand

end
end Mumford.DoubleSolid
