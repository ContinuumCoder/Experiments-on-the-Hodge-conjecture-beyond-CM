import Mumford.QuaternionTriple
import Mathlib.RingTheory.MatrixAlgebra

/-! # The tensor product of three quaternion standards as a matrix algebra -/

namespace Mumford.QuaternionTriple

open scoped Quaternion TensorProduct Kronecker
open QuaternionSplit

noncomputable section

private def wordOfTriple : (Fin 2 × Fin 2 × Fin 2) ≃ Word where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun w := (w 0, w 1, w 2)
  left_inv v := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

private theorem wordOfTriple_symm_apply (w : Word) : wordOfTriple.symm w = (w 0, w 1, w 2) := rfl

variable {L : Type*} [Field L] [CharZero L]

abbrev Factor (r b : L) := ℍ[L, r ^ 2, b]
abbrev ThreeFactors (r : L) (b : Fin 3 → L) := Factor r (b 0) ⊗[L] (Factor r (b 1) ⊗[L] Factor r (b 2))

abbrev MatrixTwo (L : Type*) := Matrix (Fin 2) (Fin 2) L

def threeMatrixTensorEquiv :
    (MatrixTwo L ⊗[L] (MatrixTwo L ⊗[L] MatrixTwo L)) ≃ₐ[L] Matrix Word Word L :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : MatrixTwo L ≃ₐ[L] MatrixTwo L)
      (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2) L)).trans (Matrix.kroneckerAlgEquiv (Fin 2) (Fin 2 × Fin 2) L)).trans
    (Matrix.reindexAlgEquiv L L wordOfTriple)

@[simp] theorem threeMatrixTensorEquiv_tmul (A : Factors L) :
    (threeMatrixTensorEquiv (L := L)) (A 0 ⊗ₜ[L] (A 1 ⊗ₜ[L] A 2)) = tensorMatrix A := by
  ext x y
  simp [threeMatrixTensorEquiv, Fin.prod_univ_three, wordOfTriple_symm_apply, Matrix.kroneckerMap_apply,
    tensorMatrix, mul_assoc]

/-- Splitting each of the three factors and taking the actual tensor-product algebra. -/
def threeFactorTensorEquiv (r : L) (b : Fin 3 → L) (hr : r ≠ 0) (hb : ∀ i, b i ≠ 0) :
    ThreeFactors r b ≃ₐ[L] Matrix Word Word L :=
  let s (i : Fin 3) := splitEquiv r (b i) hr (hb i)
  (Algebra.TensorProduct.congr (s 0) (Algebra.TensorProduct.congr (s 1) (s 2))).trans threeMatrixTensorEquiv

theorem threeFactorTensorEquiv_tmul (r : L) (b : Fin 3 → L) (hr : r ≠ 0) (hb : ∀ i, b i ≠ 0)
    (a : ∀ i, Factor r (b i)) :
    threeFactorTensorEquiv r b hr hb (a 0 ⊗ₜ[L] (a 1 ⊗ₜ[L] a 2)) =
      tensorMatrix (fun i => splitMap r (b i) (a i)) := by
  simp only [threeFactorTensorEquiv, AlgEquiv.trans_apply]
  change (threeMatrixTensorEquiv (L := L)) (splitMap r (b 0) (a 0) ⊗ₜ[L]
    (splitMap r (b 1) (a 1) ⊗ₜ[L] splitMap r (b 2) (a 2))) = _
  exact threeMatrixTensorEquiv_tmul (fun i => splitMap r (b i) (a i))

#print axioms threeFactorTensorEquiv_tmul

end

end Mumford.QuaternionTriple
