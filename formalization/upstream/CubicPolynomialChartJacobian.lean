import MumfordUpstream.CubicMovingAmbientChart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The polynomial numerator obtained by pulling a coordinate top form
back along a polynomial chart, including the Jacobian factor. -/

namespace MumfordUpstream.CubicAnalyticJets

open Matrix MvPolynomial
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-- Evaluate the coordinate polynomials of a map into an affine space. -/
def polynomialChart (P : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => eval x (P i)

theorem polynomialChart_contDiff (P : Fin n → MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ∞ (polynomialChart P) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℂ ∞ (fun x : Fin n → ℂ => eval x (P i))
  induction P i using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℂ ∞ (fun _ : Fin n → ℂ => c))
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f j hf =>
    have hj : ContDiff ℂ ∞ (fun x : Fin n → ℂ => x j) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).contDiff
    simpa only [map_mul, eval_X, Pi.mul_def] using hf.mul hj

theorem polynomialChart_fderiv_apply (P : Fin n → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (i j : Fin n) :
    fderiv ℂ (polynomialChart P) x (Pi.single j 1) i = eval x (pderiv j (P i)) := by
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
  have hF := ((polynomialChart_contDiff P).differentiable (by simp) x).hasFDerivAt
  have h := (p.hasFDerivAt.comp x hF).fderiv
  change fderiv ℂ (fun y : Fin n → ℂ => eval y (P i)) x = p.comp (fderiv ℂ (polynomialChart P) x) at h
  rw [← fderiv_eval_apply_finCoordinate (P i) x j,h]
  rfl

def polynomialChartJacobian (P : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun i j => pderiv j (P i)).det

theorem polynomialChartJacobian_eval (P : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval x (polynomialChartJacobian P) =
      (Matrix.of fun i j => fderiv ℂ (polynomialChart P) x (Pi.single j 1) i).det := by
  rw [polynomialChartJacobian, RingHom.map_det]
  congr 1
  ext i j
  exact (polynomialChart_fderiv_apply P x i j).symm

/-- Pull back a polynomial coefficient of the coordinate volume. -/
def polynomialChartPullbackNumerator (P : Fin n → MvPolynomial (Fin n) ℂ)
    (N : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  aeval P N * polynomialChartJacobian P

theorem polynomialChartPullbackNumerator_eval (P : Fin n → MvPolynomial (Fin n) ℂ)
    (N : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval x (polynomialChartPullbackNumerator P N) =
      eval (polynomialChart P x) N *
        (Matrix.of fun i j => fderiv ℂ (polynomialChart P) x (Pi.single j 1) i).det := by
  have h : (aeval x).comp (aeval P) = aeval (polynomialChart P x) := by
    ext i
    simp [polynomialChart, aeval_def]
  rw [polynomialChartPullbackNumerator,map_mul,polynomialChartJacobian_eval]
  exact congrArg (fun c : ℂ => c * _) (DFunLike.congr_fun h N)

#print axioms polynomialChartJacobian_eval
#print axioms polynomialChartPullbackNumerator_eval

end
end MumfordUpstream.CubicAnalyticJets
