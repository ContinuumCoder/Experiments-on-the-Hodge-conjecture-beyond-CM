import Mumford.CyclicPeriodResidueCotangent

/-! The differential obtained by transposing the residue pairing on
the five moving branch coordinates. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K : Type*} [Field K]

private def standardCoordinates (K : Type*) [Field K] :
    Module.Dual K (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
  (Pi.basisFun K (Fin 5)).dualBasis.equivFun

private theorem standardCoordinates_apply (f : Module.Dual K (Fin 5 → K)) (i : Fin 5) :
    standardCoordinates K f i = f (Pi.single i 1) := by
  simp [standardCoordinates,Module.Basis.equivFun_apply]

private theorem standardCoordinates_symm_apply (x v : Fin 5 → K) :
    (standardCoordinates K).symm x v = ∑ j, x j * v j := by
  have h (i : Fin 5) : (standardCoordinates K).symm x (Pi.single i 1) = x i := by
    rw [← standardCoordinates_apply,LinearEquiv.apply_symm_apply]
  have hv : (∑ j : Fin 5, v j • Pi.single j (1 : K)) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc
    _ = (standardCoordinates K).symm x (∑ j : Fin 5, v j • Pi.single j (1 : K)) := by rw [hv]
    _ = _ := by simp only [map_sum,map_smul,h,smul_eq_mul,mul_comm]

private def dualPrecomposition (e : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K)) :
    Module.Dual K (Fin 5 → K) ≃ₗ[K] Module.Dual K (Fin 5 → K) where
  toFun f := f.comp e.toLinearMap
  invFun f := f.comp e.symm.toLinearMap
  map_add' f g := by ext v; rfl
  map_smul' a f := by ext v; rfl
  left_inv f := by ext v; simp
  right_inv f := by ext v; simp

private def residueFromCoefficients (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
  (degreeLT.basis K 5).equivFun.symm.trans
    (movingResidueCoordinates p hp movingBranchIndex movingBranchIndex_injective)

/-- The linear equivalence induced by the transpose of the weighted
residue evaluation. Applying infinitesimal Torelli identifies this
matrix with the differential in the corresponding marked period coordinates. -/
def periodJacobianModel (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
  ((standardCoordinates K).symm.trans (dualPrecomposition (residueFromCoefficients p hp))).trans
    (standardCoordinates K)

theorem periodJacobianModel_apply (p : IncidenceIndex → K) (hp : Function.Injective p)
    (v : Fin 5 → K) (i : Fin 5) :
    periodJacobianModel p hp v i =
      ∑ j, v j * ((p (movingBranchIndex j))^(i:ℕ) /
        (markedDivisorPolynomial p).derivative.eval (p (movingBranchIndex j))) := by
  change standardCoordinates K ((dualPrecomposition (residueFromCoefficients p hp))
    ((standardCoordinates K).symm v)) i = _
  rw [standardCoordinates_apply]
  change (standardCoordinates K).symm v (residueFromCoefficients p hp (Pi.single i 1)) = _
  rw [standardCoordinates_symm_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : (degreeLT.basis K 5).equivFun.symm (Pi.single i 1) = degreeLT.basis K 5 i := by
    apply (degreeLT.basis K 5).equivFun.injective
    simp [Module.Basis.equivFun_apply]
  change v j * movingResidueCoordinates p hp movingBranchIndex movingBranchIndex_injective
    ((degreeLT.basis K 5).equivFun.symm (Pi.single i 1)) j = _
  rw [h,movingResidueCoordinates_apply,degreeLT.basis_val,eval_pow,eval_X]

#print axioms periodJacobianModel_apply

end

end Mumford.CyclicPeriodField
