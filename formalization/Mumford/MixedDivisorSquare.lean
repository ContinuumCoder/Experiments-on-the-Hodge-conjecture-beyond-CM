import Mumford.ExteriorSquare
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The mixed divisor square in the exterior-square model

For mixed classes in bidegree `(1,1)`, the graded product introduces one
minus sign when the right `H¹` factor of the first class passes the left
`H¹` factor of the second. With the normalized exterior embedding, the
coordinate matrix of the square is the negative of the product pairing
restricted by the antisymmetrizer.
-/

namespace Mumford.MixedDivisorSquare

open Module Mumford.ExteriorSquare Mumford.ExteriorInvariants
open Mumford.SlotInvariants Mumford.BalancedInvariants
open scoped TensorProduct

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private def tensorTable (P : Matrix FactorWord FactorWord K) : FourfoldMatrix K :=
  fun a c => ∏ i : Fin 2, P (fun l => a l i) (fun l => c l i)

private noncomputable def matrixTensor (b : Basis FactorWord K V) :
    FourfoldMatrix K →ₗ[K] TensorSquare K V ⊗[K] TensorSquare K V where
  toFun M := ∑ a : FourfoldWord, ∑ c : FourfoldWord, M a c • (wordBasis b a ⊗ₜ[K] wordBasis b c)
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

set_option maxRecDepth 2048 in
omit [CharZero K] in
private theorem matrixTensor_apply (b : Basis FactorWord K V) (M : FourfoldMatrix K) :
    matrixTensor b M = ∑ a : FourfoldWord, ∑ c : FourfoldWord,
      M a c • (wordBasis b a ⊗ₜ[K] wordBasis b c) := rfl

private noncomputable def tensorTableClass (b : Basis FactorWord K V)
    (P : Matrix FactorWord FactorWord K) : TensorSquare K V ⊗[K] TensorSquare K V :=
  matrixTensor b (tensorTable P)

/-- Form the tensor with the given matrix coefficients, then wedge the two
entries on each side. -/
noncomputable def exteriorPairOfMatrix (b : Basis FactorWord K V) :
    FourfoldMatrix K →ₗ[K] (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V) :=
  (TensorProduct.map (wedgeOfTensor K V) (wedgeOfTensor K V)).comp (matrixTensor b)

/-- The middle Künneth component of the square of a degree-one-by-degree-one
tensor, using the graded tensor-product law for the sign. -/
noncomputable def square (b : Basis FactorWord K V) (P : Matrix FactorWord FactorWord K) :
    (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V) :=
  TensorProduct.map (wedgeOfTensor K V) (wedgeOfTensor K V) ((-1 : K) • tensorTableClass b P)

omit [CharZero K] in
private theorem wordBasis_eq_tprod (b : Basis FactorWord K V) (a : FourfoldWord) :
    wordBasis b a = PiTensorProduct.tprod K (fun i => b (fun l => a l i)) := by
  rw [wordBasis, Basis.reindex_apply, Basis.piTensorProduct_apply]
  rfl

set_option maxRecDepth 2048 in
omit [CharZero K] in
/-- The original matrix coefficients weight the corresponding pairs of basis wedges. -/
theorem exteriorPairOfMatrix_basis_expansion (b : Basis FactorWord K V) (M : FourfoldMatrix K) :
    exteriorPairOfMatrix b M = ∑ a : FourfoldWord, ∑ c : FourfoldWord,
      M a c • (exteriorPower.ιMulti K 2 (fun i => b (fun l => a l i)) ⊗ₜ[K]
        exteriorPower.ιMulti K 2 (fun i => b (fun l => c l i))) := by
  simp only [exteriorPairOfMatrix, LinearMap.comp_apply, matrixTensor_apply, map_sum, map_smul,
    TensorProduct.map_tmul, wordBasis_eq_tprod, wedgeOfTensor_tprod]

set_option maxRecDepth 2048 in
omit [CharZero K] in
/-- In a basis, the square uses the wedge of the two left factors and the
wedge of the two right factors with the Koszul sign `−1`. -/
theorem square_basis_expansion (b : Basis FactorWord K V) (P : Matrix FactorWord FactorWord K) :
    square b P = -∑ a : FourfoldWord, ∑ c : FourfoldWord,
      (P (fun l => a l 0) (fun l => c l 0) * P (fun l => a l 1) (fun l => c l 1)) •
      (exteriorPower.ιMulti K 2 (fun i => b (fun l => a l i)) ⊗ₜ[K]
        exteriorPower.ιMulti K 2 (fun i => b (fun l => c l i))) := by
  let f := TensorProduct.map (wedgeOfTensor K V) (wedgeOfTensor K V)
  calc
    square b P = -(f (tensorTableClass b P)) :=
      (map_smul f (-1 : K) (tensorTableClass b P)).trans
        (neg_one_smul (R := K) (f (tensorTableClass b P)))
    _ = _ := by
      simp only [f, tensorTableClass, matrixTensor_apply, tensorTable, Fin.prod_univ_two, map_sum, map_smul,
        TensorProduct.map_tmul, wordBasis_eq_tprod, wedgeOfTensor_tprod]

set_option maxRecDepth 2048 in
omit [CharZero K] in
theorem square_smul (b : Basis FactorWord K V) (P : Matrix FactorWord FactorWord K) (c : K) :
    square b (c • P) = c ^ 2 • square b P := by
  have htable (a d : FourfoldWord) : tensorTable (c • P) a d = c ^ 2 * tensorTable P a d := by
    simp only [tensorTable, Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul]
    ring
  have hclass : tensorTableClass b (c • P) = c ^ 2 • tensorTableClass b P := by
    simp only [tensorTableClass, matrixTensor_apply, htable, Finset.smul_sum, smul_smul]
  rw [square, hclass, smul_comm (-1 : K), map_smul, ← square]

private noncomputable def bilinearCoordinates (b : Basis FactorWord K V) :
    TensorSquare K V ⊗[K] TensorSquare K V →ₗ[K] FourfoldMatrix K :=
  (TensorProduct.lift (vecMulVecBilin K K)).comp
    (TensorProduct.map (wordCoordinates b).toLinearMap (wordCoordinates b).toLinearMap)

/-- The matrix of a tensor of two exterior squares, using the normalized
embeddings of both factors. -/
noncomputable def exteriorPairMatrix (b : Basis FactorWord K V) :
    (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V) →ₗ[K] FourfoldMatrix K :=
  (bilinearCoordinates b).comp (TensorProduct.map (exteriorEmbedding K V) (exteriorEmbedding K V))

omit [CharZero K] in
private theorem bilinearCoordinates_tmul (b : Basis FactorWord K V) (a c : TensorSquare K V) :
    bilinearCoordinates b (a ⊗ₜ[K] c) = Matrix.vecMulVec (wordCoordinates b a) (wordCoordinates b c) := by
  simp [bilinearCoordinates, vecMulVecBilin]

theorem exteriorPairMatrix_tmul (b : Basis FactorWord K V) (a c : ⋀[K]^2 V) :
    exteriorPairMatrix b (a ⊗ₜ[K] c) = Matrix.vecMulVec
      (wordCoordinates b (exteriorEmbedding K V a)) (wordCoordinates b (exteriorEmbedding K V c)) := by
  simp only [exteriorPairMatrix, LinearMap.comp_apply, TensorProduct.map_tmul, bilinearCoordinates_tmul]

/-- Applying the same degree-one action to both exterior factors is a
matrix action on the two axes of their tensor. -/
theorem exteriorPairMatrix_covariant (b : Basis FactorWord K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (z : (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V)) :
    let Q := tensorPower (I := Fin 2) M
    let R := exteriorPower.map 2 (factorAction b M)
    exteriorPairMatrix b (TensorProduct.map R R z) = Q * exteriorPairMatrix b z * Q.transpose := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, exteriorPairMatrix_tmul, exteriorEmbedding_map,
      wordCoordinates_tensorSquareMap]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul, mul_add]

/-- The coordinate tensor is supported on the alternating summand. -/
theorem exteriorPairMatrix_supported (b : Basis FactorWord K V)
    (z : (⋀[K]^2 V) ⊗[K] (⋀[K]^2 V)) :
    exteriorProjector * exteriorPairMatrix b z = exteriorPairMatrix b z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [exteriorPairMatrix_tmul, Matrix.mul_vecMulVec, ← wordCoordinates_antisymmetrizer,
      ← exteriorEmbedding_wedgeOfTensor, wedgeOfTensor_exteriorEmbedding]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

omit [CharZero K] in
private theorem wordCoordinates_basis (b : Basis FactorWord K V) (a c : FourfoldWord) :
    wordCoordinates b (wordBasis b a) c = if c = a then 1 else 0 := by
  classical
  change (wordBasis b).repr (wordBasis b a) c = _
  simp [Basis.repr_self, Finsupp.single_apply, eq_comm]

omit [CharZero K] in
private theorem bilinearCoordinates_injective (b : Basis FactorWord K V) :
    Function.Injective (bilinearCoordinates b) := by
  classical
  let B := (wordBasis b).tensorProduct (wordBasis b)
  have hcoord (a c : FourfoldWord) :
      (Matrix.entryLinearMap K K a c).comp (bilinearCoordinates b) = B.coord (a, c) := by
    apply B.ext
    rintro ⟨u, v⟩
    change bilinearCoordinates b ((wordBasis b).tensorProduct (wordBasis b) (u, v)) a c =
      B.repr (B (u, v)) (a, c)
    simp only [Basis.tensorProduct_apply, bilinearCoordinates_tmul, Matrix.vecMulVec,
      Matrix.of_apply, wordCoordinates_basis, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
    by_cases h₀ : a = u <;> by_cases h₁ : c = v <;> simp [h₀, h₁, eq_comm]
  intro x y h
  apply B.repr.injective
  ext uv
  obtain ⟨u, v⟩ := uv
  have hc := congrArg (fun M : FourfoldMatrix K => M u v) h
  exact (((LinearMap.congr_fun (hcoord u v) x).symm).trans hc).trans
    (LinearMap.congr_fun (hcoord u v) y)

/-- The normalized matrix comparison is faithful on the tensor product
of the two actual exterior-square models. -/
theorem exteriorPairMatrix_injective (b : Basis FactorWord K V) :
    Function.Injective (exteriorPairMatrix b) := by
  let f := TensorProduct.map (exteriorEmbedding K V) (exteriorEmbedding K V)
  let g := TensorProduct.map (wedgeOfTensor K V) (wedgeOfTensor K V)
  have hfg : Function.LeftInverse g f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [f, g, TensorProduct.map_tmul, wedgeOfTensor_exteriorEmbedding]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (bilinearCoordinates_injective b).comp hfg.injective

omit [CharZero K] in
private theorem bilinearCoordinates_matrixTensor (b : Basis FactorWord K V)
    (M : FourfoldMatrix K) : bilinearCoordinates b (matrixTensor b M) = M := by
  classical
  apply Matrix.ext
  intro a c
  simp only [matrixTensor_apply, map_sum, map_smul, bilinearCoordinates_tmul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec, Matrix.of_apply, wordCoordinates_basis,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [CharZero K] in
private theorem bilinearCoordinates_antisymmetrizers (b : Basis FactorWord K V)
    (z : TensorSquare K V ⊗[K] TensorSquare K V) :
    bilinearCoordinates b (TensorProduct.map (antisymmetrizer K V) (antisymmetrizer K V) z) =
      exteriorProjector * bilinearCoordinates b z * exteriorProjector.transpose := by
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    simp only [TensorProduct.map_tmul, bilinearCoordinates_tmul, wordCoordinates_antisymmetrizer]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]

omit [CharZero K] in
private theorem pairEmbedding_wedge :
    (TensorProduct.map (exteriorEmbedding K V) (exteriorEmbedding K V)).comp
      (TensorProduct.map (wedgeOfTensor K V) (wedgeOfTensor K V)) =
        TensorProduct.map (antisymmetrizer K V) (antisymmetrizer K V) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp [exteriorEmbedding_wedgeOfTensor]

set_option maxRecDepth 2048 in
omit [CharZero K] in
/-- The two normalized exterior embeddings give the matrix obtained by
projecting the original matrix in both factors. -/
theorem exteriorPairMatrix_exteriorPairOfMatrix (b : Basis FactorWord K V) (M : FourfoldMatrix K) :
    exteriorPairMatrix b (exteriorPairOfMatrix b M) =
      exteriorProjector * M * exteriorProjector.transpose := by
  have hcomp := LinearMap.congr_fun (pairEmbedding_wedge (K := K) (V := V)) (matrixTensor b M)
  simp only [LinearMap.comp_apply] at hcomp
  simp only [exteriorPairMatrix, exteriorPairOfMatrix, LinearMap.comp_apply]
  rw [hcomp, bilinearCoordinates_antisymmetrizers, bilinearCoordinates_matrixTensor]

omit [CharZero K] in
/-- The normalized exterior-square projector is symmetric in the word basis. -/
theorem exteriorProjector_transpose :
    (exteriorProjector : FourfoldMatrix K).transpose = exteriorProjector := by
  have hswap : ((permuteWords globalSwap : Equiv.Perm FourfoldWord)⁻¹) = permuteWords globalSwap := by
    apply Equiv.ext
    intro a
    funext l i
    fin_cases i <;> rfl
  unfold exteriorProjector permutationMatrix
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_permMatrix, hswap]

private theorem exteriorProjector_idempotent (b : Basis FactorWord K V) :
    (exteriorProjector : FourfoldMatrix K) * exteriorProjector = exteriorProjector := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul]
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := (wordCoordinates b).surjective a
  change (exteriorProjector : FourfoldMatrix K).mulVec
    (exteriorProjector.mulVec (wordCoordinates b z)) = exteriorProjector.mulVec (wordCoordinates b z)
  rw [← wordCoordinates_antisymmetrizer, ← wordCoordinates_antisymmetrizer,
    ← exteriorEmbedding_wedgeOfTensor, ← exteriorEmbedding_wedgeOfTensor, wedgeOfTensor_exteriorEmbedding]

omit [CharZero K] in
private theorem tensorTable_factorMatrix :
    tensorTable (factorMatrix (fun _ => omegaMatrix (k := K))) = gramMatrix := by
  apply Matrix.ext
  intro a c
  unfold tensorTable factorMatrix gramMatrix tensorPower
  exact Finset.prod_comm

omit [CharZero K] in
/-- The product pairing respects the exterior-square projector. -/
theorem gramMatrix_commutes_exteriorProjector :
    Commute (gramMatrix : FourfoldMatrix K) exteriorProjector := by
  have hp := (permutationMatrix_commutes_tensorPower globalSwap (fun _ => omegaMatrix (k := K))).eq
  change gramMatrix * ((1 / 2 : K) • (1 - permutationMatrix globalSwap)) =
    ((1 / 2 : K) • (1 - permutationMatrix globalSwap)) * gramMatrix
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, one_mul]
  exact congrArg ((1 / 2 : K) • ·) (congrArg (gramMatrix - ·) hp.symm)

set_option maxRecDepth 2048 in
/-- For the product polarization its mixed square has matrix
`−gramMatrix * exteriorProjector` in the two exterior factors. -/
theorem square_product_polarization_matrix (b : Basis FactorWord K V) :
    exteriorPairMatrix b (square b (factorMatrix (fun _ => omegaMatrix (k := K)))) =
      -(gramMatrix * exteriorProjector) := by
  let P := factorMatrix (fun _ => omegaMatrix (k := K))
  change exteriorPairMatrix b (square b P) = _
  have hcomp := LinearMap.congr_fun (pairEmbedding_wedge (K := K) (V := V))
    ((-1 : K) • tensorTableClass b P)
  have htable : bilinearCoordinates b (tensorTableClass b P) = tensorTable P :=
    bilinearCoordinates_matrixTensor b (tensorTable P)
  simp only [LinearMap.comp_apply] at hcomp
  simp only [exteriorPairMatrix, square, LinearMap.comp_apply]
  rw [hcomp, map_smul, map_smul, bilinearCoordinates_antisymmetrizers, htable,
    show tensorTable P = (gramMatrix : FourfoldMatrix K) from tensorTable_factorMatrix,
    exteriorProjector_transpose, ← gramMatrix_commutes_exteriorProjector.eq, mul_assoc,
    exteriorProjector_idempotent b, neg_one_smul (R := K)]

/-- Using the ambient product polarization matrix to identify the two
exterior factors, the resulting operator is minus the exterior projector. -/
theorem square_product_polarization_endomorphism (b : Basis FactorWord K V)
    (inverseGram : FourfoldMatrix K) (hGram : inverseGram * gramMatrix = 1) :
    inverseGram * exteriorPairMatrix b (square b (factorMatrix (fun _ => omegaMatrix (k := K)))) =
      -exteriorProjector := by
  rw [square_product_polarization_matrix, mul_neg, ← mul_assoc, hGram, one_mul]

theorem square_scaled_product_polarization_matrix (b : Basis FactorWord K V) (c : K) :
    exteriorPairMatrix b (square b (c • factorMatrix (fun _ => omegaMatrix (k := K)))) =
      -(c ^ 2 • (gramMatrix * exteriorProjector)) := by
  rw [square_smul, map_smul, square_product_polarization_matrix, smul_neg]

end Mumford.MixedDivisorSquare
