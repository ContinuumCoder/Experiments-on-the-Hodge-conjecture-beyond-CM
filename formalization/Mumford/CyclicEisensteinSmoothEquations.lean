import Mumford.CyclicEisensteinFiniteJacobian
import Mumford.SmoothByJacobianMinors

/-! The Eisenstein equations are smooth over the entire finite parameter line. -/

namespace Mumford.CyclicEisensteinAffineNormalization

open MvPolynomial Mumford.Cubic Mumford.CyclicPeriodField Mumford.SmoothByJacobianMinors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def parameterPolynomial (f : Polynomial ℂ) : MvPolynomial (Fin 3) ℂ :=
  Polynomial.aeval (X 0) f

theorem parameterPolynomial_apply {A : Type} [CommRing A] [Algebra ℂ A]
    (v : Fin 3 → A) (f : Polynomial ℂ) :
    aeval v (parameterPolynomial f) = Polynomial.aeval (v 0) f := by
  simpa only [parameterPolynomial, aeval_X] using
    (Polynomial.aeval_algHom_apply (aeval v) (X 0) f).symm

private theorem parameterPolynomial_eval (v : Fin 3 → ℂ) (f : Polynomial ℂ) :
    eval v (parameterPolynomial f) = f.eval (v 0) :=
  parameterPolynomial_apply v f

private theorem pderiv_parameterPolynomial (i : Fin 3) (f : Polynomial ℂ) :
    pderiv i (parameterPolynomial f) =
      if i = 0 then parameterPolynomial f.derivative else 0 := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    simp only [parameterPolynomial, map_add]
    rw [show (Polynomial.aeval (X (0 : Fin 3))) g = parameterPolynomial g from rfl,
      show (Polynomial.aeval (X (0 : Fin 3))) h = parameterPolynomial h from rfl, hg, hh]
    split <;> first | rfl | exact zero_add _
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp only [parameterPolynomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, pderiv_C_mul, pderiv_pow, pderiv_X]
    by_cases hi : i = 0
    · subst i
      simp [map_natCast] <;> ring
    · simp [hi]

/-- The equation order is (w^2-Q(t)), (y^3-P(t)w). The variable
order is (t,y,w). -/
def finiteEquations (p : IncidenceIndex → ℂ) : Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![X 2 ^ 2 - parameterPolynomial (lastBranchPolynomial p),
    X 1 ^ 3 - parameterPolynomial (firstBranchPolynomial p) * X 2]

private theorem finiteJacobian_eval (p : IncidenceIndex → ℂ) (v : Fin 3 → ℂ)
    (j : Fin 2) (i : Fin 3) :
    eval v (pderiv i (finiteEquations p j)) =
      finiteJacobian p (v 0) (v 1) (v 2) j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [finiteEquations, finiteJacobian, map_sub, pderiv_mul, pderiv_pow,
      pderiv_X, pderiv_parameterPolynomial, parameterPolynomial_eval]
  exact mul_comm _ _

private theorem finiteJacobianMinor_eval (p : IncidenceIndex → ℂ) (v : Fin 3 → ℂ)
    (c : Fin 2 ↪ Fin 3) :
    eval v (jacobianMinor (finiteEquations p) c) =
      ((finiteJacobian p (v 0) (v 1) (v 2)).submatrix (fun j => j) c).det := by
  unfold jacobianMinor
  rw [RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext i j : 1
  exact finiteJacobian_eval p v i (c j)

theorem finiteEquationAlgebra_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Algebra.Smooth ℂ (EquationAlgebra (finiteEquations p)) := by
  apply equationAlgebra_smooth
  intro v hv
  have h0 : v 2^2 = (lastBranchPolynomial p).eval (v 0) := by
    have h := hv (0 : Fin 2)
    change eval v (X 2^2 - parameterPolynomial (lastBranchPolynomial p)) = 0 at h
    simpa only [map_sub, map_pow, eval_X, parameterPolynomial_eval, sub_eq_zero] using h
  have h1 : v 1^3 = (firstBranchPolynomial p).eval (v 0) * v 2 := by
    have h := hv (1 : Fin 2)
    change eval v (X 1^3 - parameterPolynomial (firstBranchPolynomial p)*X 2) = 0 at h
    simpa only [map_sub, map_pow, map_mul, eval_X, parameterPolynomial_eval, sub_eq_zero] using h
  obtain ⟨c, hc⟩ := finiteJacobian_exists_nonzero_minor p hp (v 0) (v 1) (v 2) h0 h1
  exact ⟨c, (finiteJacobianMinor_eval p v c).symm ▸ hc⟩

#print axioms finiteEquationAlgebra_smooth

end

end Mumford.CyclicEisensteinAffineNormalization
