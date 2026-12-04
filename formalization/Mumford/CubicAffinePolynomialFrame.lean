import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Pi

/-! An invertible affine frame acts on actual polynomial rings
by substitution, with the expected evaluation map. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 5000000

variable {K σ : Type*} [Field K] [Infinite K] [Fintype σ] [DecidableEq σ]

def affineFrameSubstitution (L : (σ → K) ≃ₗ[K] (σ → K)) (p : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => C (p i) + ∑ j, C (L (Pi.single j 1) i) * X j)

theorem eval_affineFrameSubstitution (L : (σ → K) ≃ₗ[K] (σ → K))
    (p a : σ → K) (Q : MvPolynomial σ K) :
    eval a (affineFrameSubstitution L p Q) = eval (p + L a) Q := by
  have h (a : σ → K) : (∑ j, a j • Pi.single j (1 : K)) = a := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  have he : (eval a).comp (affineFrameSubstitution L p).toRingHom = eval (p + L a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affineFrameSubstitution]
    · intro i
      rw [RingHom.comp_apply,eval_X]
      change eval a (affineFrameSubstitution L p (X i)) = (p + L a) i
      rw [affineFrameSubstitution,aeval_X,map_add,map_sum,eval_C,Pi.add_apply]
      conv_rhs => rw [← h a, map_sum,Finset.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,eval_C,eval_X,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact DFunLike.congr_fun he Q

def affineFramePolynomialEquiv (L : (σ → K) ≃ₗ[K] (σ → K)) (p : σ → K) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (affineFrameSubstitution L p) (affineFrameSubstitution L.symm (-(L.symm p))) (by
    apply AlgHom.ext
    intro Q
    apply MvPolynomial.funext
    intro a
    change eval a (affineFrameSubstitution L p (affineFrameSubstitution L.symm (-(L.symm p)) Q)) = eval a Q
    rw [eval_affineFrameSubstitution,eval_affineFrameSubstitution]
    simp) (by
    apply AlgHom.ext
    intro Q
    apply MvPolynomial.funext
    intro a
    change eval a (affineFrameSubstitution L.symm (-(L.symm p)) (affineFrameSubstitution L p Q)) = eval a Q
    rw [eval_affineFrameSubstitution,eval_affineFrameSubstitution]
    simp)

theorem eval_affineFramePolynomialEquiv (L : (σ → K) ≃ₗ[K] (σ → K))
    (p a : σ → K) (Q : MvPolynomial σ K) :
    eval a (affineFramePolynomialEquiv L p Q) = eval (p + L a) Q :=
  eval_affineFrameSubstitution L p a Q

#print axioms affineFramePolynomialEquiv

end
end Mumford.Cubic.Toric
