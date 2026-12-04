import Mumford.PowerTensorCoordinates

/-! # Reconstruction of a two-slot word matrix -/

namespace Mumford.PowerTensorCoordinates

open Module
open scoped TensorProduct

noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem splitIndices_one (i : SlotFactors I 1) (x y : BalancedWord 1)
    (b : Basis (I × FactorWord) K V) :
    (fun j => b (splitIndices I 1 (i, x, y) j)) =
      ![b (i 0, fun l => x l 0), b (i 1, fun l => y l 0)] := by
  funext j
  fin_cases j <;> rfl

set_option maxHeartbeats 700000 in
/-- Reconstruction from a single two-slot matrix is the indicated sum
of ordered pure tensors in the two chosen factors. -/
theorem balancedCoordinates_one_single (b : Basis (I × FactorWord) K V)
    (i : SlotFactors I 1) (M : BalancedWord 1 → BalancedWord 1 → K) :
    (balancedCoordinates 1 b).symm (Pi.single i M) =
      ∑ x : BalancedWord 1, ∑ y : BalancedWord 1, M x y •
        PiTensorProduct.tprod K (![b (i 0, fun l => x l 0), b (i 1, fun l => y l 0)] : Fin 2 → V) := by
  classical
  let W := ((Basis.piTensorProduct (fun _ : Fin 2 => b)).reindex (splitIndices I 1).symm)
  let f : SlotFactors I 1 → BalancedWord 1 → BalancedWord 1 → K := Pi.single i M
  change W.equivFun.symm (fun a => f a.1 a.2.1 a.2.2) = _
  rw [Basis.equivFun_symm_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have hf : f i = M := Pi.single_eq_same _ _
    rw [hf]
    dsimp only [W]
    rw [Basis.reindex_apply, Equiv.symm_symm, Basis.piTensorProduct_apply, splitIndices_one]
  · intro j _ h
    have hf : f j = 0 := Pi.single_eq_of_ne h _
    simp [hf]
  · simp

#print axioms balancedCoordinates_one_single

end

end Mumford.PowerTensorCoordinates
