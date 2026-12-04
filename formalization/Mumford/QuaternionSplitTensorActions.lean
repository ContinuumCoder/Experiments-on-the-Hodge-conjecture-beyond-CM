import Mumford.QuaternionConjugateFactors
import Mumford.QuaternionOperatorDescent

/-! # The arithmetic descent operations on the conjugate tensor factors -/

namespace Mumford.QuaternionMatrixDescent

open Mumford.QuaternionSplit Mumford.QuaternionTriple Mumford.QuaternionSector
open Matrix
open scoped Quaternion TensorProduct

noncomputable section

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

private def reorderEquiv (π : Equiv.Perm (Fin 3)) : Word ≃ Word where
  toFun := reorder π
  invFun := reorder π.symm
  left_inv x := by funext i; simp [reorder]
  right_inv x := by funext i; simp [reorder]

/-- Scalar conjugation and the permutation of the tensor labels act on the
matrix entries by the same conjugation and simultaneous permutation. -/
theorem sectorGaloisAction_mulVec (τ : Fin 3 ≃ (E →ₐ[K] L)) (σ : L ≃ₐ[K] L)
    (A : Factors L) (v : Word → L) :
    sectorGaloisAction τ σ ((tensorMatrix A).mulVec v) =
      (tensorMatrix (fun i => (A ((embeddingPerm τ σ).symm i)).map σ)).mulVec (sectorGaloisAction τ σ v) := by
  funext x
  let π := embeddingPerm τ σ
  change σ ((tensorMatrix A).mulVec v (reorder π x)) = _
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  symm
  refine Fintype.sum_equiv (reorderEquiv π) _ _ fun y => ?_
  change tensorMatrix (fun i => (A (π.symm i)).map σ) x y * σ (v (reorder π y)) =
    σ (tensorMatrix A (reorder π x) (reorder π y)) * σ (v (reorder π y))
  rw [tensorMatrix_reorder]
  simp [tensorMatrix, map_prod, Matrix.map_apply, Function.comp_apply]

/-- The action over the quadratic field is the descent on the actual
quaternion factors, with each factor moved to the embedding induced by Galois. -/
theorem sectorGaloisAction_mulVec_conjugateTensor {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra k L] [CharZero L]
    (τ : Fin 3 ≃ (E →ₐ[K] L)) (g : L ≃ₐ[K] L) (σ : Fin 3 → F →ₐ[k] L)
    (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0) (ha : ∀ i, σ i a = r ^ 2)
    (s : Fin 3 → L) (q : Fin 3 → ℍ[F,a,b]) (hrFix : g r = r)
    (hσ : ∀ i x, g (σ i x) = σ (embeddingPerm τ g i) x) (v : SplitModule L) :
    let T := conjugateTensorEquiv σ a b r hr hb ha
    let π := embeddingPerm τ g
    let u (i : Fin 3) := conjugateTmul (σ i) a b (s i) (q i)
    let u' (i : Fin 3) := conjugateTmul (σ i) a b (g (s (π.symm i))) (q (π.symm i))
    sectorGaloisAction τ g ((T (u 0 ⊗ₜ[L] (u 1 ⊗ₜ[L] u 2))).mulVec v) =
      (T (u' 0 ⊗ₜ[L] (u' 1 ⊗ₜ[L] u' 2))).mulVec (sectorGaloisAction τ g v) := by
  dsimp only
  let π := embeddingPerm τ g
  rw [conjugateTensorEquiv_tmul σ a b r hr hb ha s q,
    conjugateTensorEquiv_tmul σ a b r hr hb ha (fun i => g (s (π.symm i))) (fun i => q (π.symm i)),
    sectorGaloisAction_mulVec]
  congr 2
  funext i
  have hc (x : F) : g (σ ((embeddingPerm τ g).symm i) x) = σ i x := by
    rw [hσ, Equiv.apply_symm_apply]
  rw [splitMap_matrix, splitMap_matrix]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_add, map_sub, hc, hrFix] <;> rfl

/-- On the quadratic involution, a change of sign of the chosen square
root is represented by the product of the three second generators. -/
theorem quadraticOperator_mulVec_quaternion (t : L ≃+* L) (r : L) (hroot : t r = -r)
    (b : Fin 3 → L) (a : ∀ i, ℍ[L, r ^ 2, b i]) (v : SplitModule L) :
    quadraticOperator t (fun i => t (b i)) ((tensorMatrix (fun i => splitMap r (b i) (a i))).mulVec v) =
      (tensorMatrix fun i => splitMap r (t (b i))
        ⟨t (a i).re, t (a i).imI, t (a i).imJ, t (a i).imK⟩).mulVec (quadraticOperator t (fun i => t (b i)) v) := by
  let M := tensorMatrix (fun i => splitMap r (b i) (a i))
  let N := tensorMatrix fun i => splitMap r (t (b i))
    ⟨t (a i).re, t (a i).imI, t (a i).imJ, t (a i).imK⟩
  let T := tensorMatrix (fun i => secondGenerator (t (b i)))
  have h : T * M.map t = N * T := by
    simp only [M, N, T, tensorMatrix_map, tensorMatrix_mul]
    congr 1
    funext i
    exact splitMap_coefficients_opposite_root t r (b i) hroot (a i)
  have hv : (fun x => t (M.mulVec v x)) = (M.map t).mulVec (fun x => t (v x)) := by
    funext x
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  change T.mulVec (fun x => t (M.mulVec v x)) = N.mulVec (T.mulVec (fun x => t (v x)))
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- The quadratic operation on the actual scalar-extended quaternion factors
conjugates their scalar coefficients and fixes the elements of the original algebra. -/
theorem quadraticOperator_mulVec_conjugateTensor {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra k L] [CharZero L]
    (σ : Fin 3 → F →ₐ[k] L) (a b : F) (r : L) (hr : r ≠ 0) (hb : b ≠ 0)
    (ha : ∀ i, σ i a = r ^ 2) (s : Fin 3 → L) (q : Fin 3 → ℍ[F,a,b])
    (t : L ≃+* L) (hroot : t r = -r) (hFix : ∀ i x, t (σ i x) = σ i x) (v : SplitModule L) :
    let T := conjugateTensorEquiv σ a b r hr hb ha
    let B := fun i => σ i b
    let u (i : Fin 3) := conjugateTmul (σ i) a b (s i) (q i)
    let u' (i : Fin 3) := conjugateTmul (σ i) a b (t (s i)) (q i)
    quadraticOperator t B ((T (u 0 ⊗ₜ[L] (u 1 ⊗ₜ[L] u 2))).mulVec v) =
      (T (u' 0 ⊗ₜ[L] (u' 1 ⊗ₜ[L] u' 2))).mulVec (quadraticOperator t B v) := by
  dsimp only
  rw [conjugateTensorEquiv_tmul σ a b r hr hb ha s q,
    conjugateTensorEquiv_tmul σ a b r hr hb ha (fun i => t (s i)) q]
  let B (i : Fin 3) := σ i b
  let x (i : Fin 3) : ℍ[L, r ^ 2, B i] :=
    ⟨σ i (q i).re, σ i (q i).imI, σ i (q i).imJ, σ i (q i).imK⟩
  have hB : (fun i => t (B i)) = B := funext (fun i => hFix i b)
  have h := quadraticOperator_mulVec_quaternion t r hroot B (fun i => s i • x i) v
  have hsource : (fun i => splitMap r (B i) (s i • x i)) =
      (fun i => s i • splitMap r (B i) (x i)) := funext (fun i => map_smul _ _ _)
  rw [hsource] at h
  simp only [splitMap_matrix] at h ⊢
  simpa [B, x, hFix, hB, mul_add, mul_sub, mul_assoc, mul_left_comm, mul_comm] using h

#print axioms sectorGaloisAction_mulVec
#print axioms sectorGaloisAction_mulVec_conjugateTensor
#print axioms quadraticOperator_mulVec_quaternion
#print axioms quadraticOperator_mulVec_conjugateTensor

end

end Mumford.QuaternionMatrixDescent
