import Mumford.PolarizationRankOne

/-! # Alternating tensors in the ordinary binary tensor product -/

namespace Mumford.ExteriorSquare

open Module Mumford.ExteriorInvariants Mumford.SlotInvariants
open scoped TensorProduct

noncomputable section

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The finite-family tensor product on two positions maps to the usual
binary tensor product in position order. -/
def tensorPair : TensorSquare K V →ₗ[K] V ⊗[K] V :=
  PiTensorProduct.lift
    { toFun := fun x => x 0 ⊗ₜ[K] x 1
      map_update_add' := by
        intro _ x i y z
        fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
      map_update_smul' := by
        intro _ x i r y
        fin_cases i <;> simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul] }

@[simp] theorem tensorPair_tprod (v : Fin 2 → V) :
    tensorPair K V (PiTensorProduct.tprod K v) = v 0 ⊗ₜ[K] v 1 := by
  rw [tensorPair, PiTensorProduct.lift.tprod]
  rfl

/-- With the normalized exterior embedding a wedge maps to one half
of the alternating tensor. -/
theorem tensorPair_exteriorEmbedding_ιMulti (v : Fin 2 → V) :
    tensorPair K V (exteriorEmbedding K V (exteriorPower.ιMulti K 2 v)) =
      (1 / 2 : K) • (v 0 ⊗ₜ[K] v 1 - v 1 ⊗ₜ[K] v 0) := by
  rw [← wedgeOfTensor_tprod K V v, exteriorEmbedding_wedgeOfTensor]
  simp [antisymmetrizer, tensorSwap, Equiv.symm_swap]

variable {K V} [Algebra ℚ K]

private def factorPositions : FourfoldWord ≃ FactorWord × FactorWord where
  toFun w := (fun l => w l 0, fun l => w l 1)
  invFun p l := ![p.1 l, p.2 l]
  left_inv w := by funext l i; fin_cases i <;> rfl
  right_inv p := by apply Prod.ext <;> funext l <;> rfl

/-- The binary tensor of a vector with the alternating coordinates has the
product-pairing coefficients in the two degree-one bases. -/
theorem tensorPair_of_polarizationVector (b : Basis FactorWord K V)
    (v : TensorSquare K V) (a : K) (h : wordCoordinates b v = a • polarizationVector) :
    tensorPair K V v = ∑ p : FactorWord × FactorWord,
      (a • factorMatrix (fun _ => Mumford.BalancedInvariants.omegaMatrix (k := K))) p.1 p.2 •
        (b p.1 ⊗ₜ[K] b p.2) := by
  classical
  have hB (w : FourfoldWord) : wordBasis b w = PiTensorProduct.tprod K (fun j => b (fun l => w l j)) := by
    rw [wordBasis, Basis.reindex_apply, Basis.piTensorProduct_apply]
    rfl
  have hcoeff (w : FourfoldWord) : (wordBasis b).repr v w = a * polarizationVector w := by
    exact congrFun h w
  conv_lhs => rw [← (wordBasis b).sum_repr v]
  simp only [map_sum, map_smul, hB, tensorPair_tprod, hcoeff]
  refine Fintype.sum_equiv factorPositions _ _ fun w => ?_
  rw [polarizationVector_factorMatrix]
  rfl

#print axioms tensorPair_exteriorEmbedding_ιMulti
#print axioms tensorPair_of_polarizationVector

end

end Mumford.ExteriorSquare
