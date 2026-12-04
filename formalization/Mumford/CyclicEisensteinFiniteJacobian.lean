import Mumford.CyclicEisensteinIntegralCoefficients
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The affine Eisenstein chart has a rank-two Jacobian at every complex point. -/

namespace Mumford.CyclicEisensteinAffineNormalization

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

private abbrev P := firstBranchPolynomial (K := ℂ)
private abbrev Q := lastBranchPolynomial (K := ℂ)

/-- The columns are the derivatives in the order (t,y,w). -/
def finiteJacobian (p : IncidenceIndex → ℂ) (t y w : ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![-(Q p).derivative.eval t, 0, 2*w;
    -(P p).derivative.eval t*w, 3*y^2, -(P p).eval t]

private def columnsTW : Fin 2 ↪ Fin 3 :=
  ⟨![0, 2], by intro a b; fin_cases a <;> fin_cases b <;> decide⟩

private def columnsYW : Fin 2 ↪ Fin 3 :=
  ⟨![1, 2], by intro a b; fin_cases a <;> fin_cases b <;> decide⟩

@[simp] private theorem columnsTW_zero : columnsTW 0 = 0 := rfl
@[simp] private theorem columnsTW_one : columnsTW 1 = 2 := rfl
@[simp] private theorem columnsYW_zero : columnsYW 0 = 1 := rfl
@[simp] private theorem columnsYW_one : columnsYW 1 = 2 := rfl

theorem productDerivative_eval_ne_zero (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (t : ℂ) (hr : (P p * Q p).eval t = 0) :
    (derivative (P p * Q p)).eval t ≠ 0 := by
  have hsf : Squarefree (P p * Q p) := by
    simpa only [coverBranchPolynomial, CoverType.firstExponent, pow_one]
      using Mumford.CyclicGaussianIntegralCoefficients.gaussianBranchPolynomial_squarefree p hp
  have hsep := PerfectField.separable_iff_squarefree.mpr hsf
  obtain ⟨a, b, h⟩ := hsep
  have he := congrArg (Polynomial.evalRingHom t) h
  have hr' : (P p).eval t * (Q p).eval t = 0 := by simpa only [eval_mul] using hr
  simp only [map_add, map_mul, map_one, coe_evalRingHom] at he
  intro hzero
  exact zero_ne_one (by simpa only [hr', hzero, mul_zero, add_zero] using he)

/-- At every solution of the two finite equations, a two-column minor
of their Jacobian has nonzero determinant. -/
theorem finiteJacobian_exists_nonzero_minor (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (t y w : ℂ)
    (hw : w^2 = (Q p).eval t) (hy : y^3 = (P p).eval t*w) :
    ∃ c : Fin 2 ↪ Fin 3,
      ((finiteJacobian p t y w).submatrix (fun i => i) c).det ≠ 0 := by
  by_cases hY : y = 0
  · by_cases hW : w = 0
    · have hQ : (Q p).eval t = 0 := by simpa [hW] using hw.symm
      have h := productDerivative_eval_ne_zero p hp t (by simp [hQ])
      rw [derivative_mul, eval_add, eval_mul, eval_mul, hQ, mul_zero, zero_add] at h
      refine ⟨columnsTW, ?_⟩
      simpa [Matrix.det_fin_two, Matrix.submatrix, finiteJacobian, hW, mul_comm] using h
    · have hP : (P p).eval t = 0 := by
        rw [hY, zero_pow (by decide : (3 : ℕ) ≠ 0), eq_comm] at hy
        exact (mul_eq_zero.mp hy).resolve_right hW
      have h := productDerivative_eval_ne_zero p hp t (by simp [hP])
      rw [derivative_mul, eval_add, eval_mul, eval_mul, hP, zero_mul, add_zero] at h
      have hP' : (P p).derivative.eval t ≠ 0 := left_ne_zero_of_mul h
      refine ⟨columnsTW, ?_⟩
      simp [Matrix.det_fin_two, Matrix.submatrix, finiteJacobian, hP, hP', hW]
  · have hW : w ≠ 0 := by
      intro he
      rw [he, mul_zero] at hy
      exact pow_ne_zero _ hY hy
    refine ⟨columnsYW, ?_⟩
    simp [Matrix.det_fin_two, Matrix.submatrix, finiteJacobian, hY, hW]

#print axioms finiteJacobian_exists_nonzero_minor

end

end Mumford.CyclicEisensteinAffineNormalization
