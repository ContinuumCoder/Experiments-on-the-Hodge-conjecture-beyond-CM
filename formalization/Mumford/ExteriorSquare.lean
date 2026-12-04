import Mumford.ExteriorInvariants

/-!
# The exterior square inside the actual tensor square

The normalized `exteriorPower.toTensorPower` has the wedge map as a left
inverse. The other composition is the antisymmetrizer. In the basis of
words this antisymmetrizer is the matrix used in `ExteriorInvariants`.
-/

namespace Mumford.ExteriorSquare

open Module Mumford.ExteriorInvariants Mumford.SlotInvariants
open scoped TensorProduct

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

abbrev TensorSquare (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  ⨂[K]^2 V

noncomputable def tensorSwap : TensorSquare K V →ₗ[K] TensorSquare K V :=
  (PiTensorProduct.reindex K (fun _ : Fin 2 => V) (Equiv.swap 0 1)).toLinearMap

noncomputable def wedgeOfTensor : TensorSquare K V →ₗ[K] ⋀[K]^2 V :=
  PiTensorProduct.lift (exteriorPower.ιMulti K 2).toMultilinearMap

noncomputable def exteriorEmbedding : (⋀[K]^2 V) →ₗ[K] TensorSquare K V :=
  (1 / 2 : K) • exteriorPower.toTensorPower K V 2

noncomputable def antisymmetrizer : TensorSquare K V →ₗ[K] TensorSquare K V :=
  (1 / 2 : K) • (LinearMap.id - tensorSwap K V)

omit [CharZero K] in
private theorem tensorSwap_tprod (v : Fin 2 → V) :
    tensorSwap K V (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (v ∘ Equiv.swap 0 1) := by
  simp [tensorSwap, Equiv.symm_swap, Function.comp_def]

omit [CharZero K] in
@[simp] theorem wedgeOfTensor_tprod (v : Fin 2 → V) :
    wedgeOfTensor K V (PiTensorProduct.tprod K v) = exteriorPower.ιMulti K 2 v := by
  rw [wedgeOfTensor, PiTensorProduct.lift.tprod]
  rfl

omit [CharZero K] in
private theorem exteriorEmbedding_ιMulti (v : Fin 2 → V) :
    exteriorEmbedding K V (exteriorPower.ιMulti K 2 v) =
      (1 / 2 : K) • (PiTensorProduct.tprod K v - PiTensorProduct.tprod K (v ∘ Equiv.swap 0 1)) := by
  classical
  have hone_swap : (1 : TwoSlotPerm) ≠ Equiv.swap 0 1 := by decide
  have hperm : (Finset.univ : Finset TwoSlotPerm) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact perm_eq_one_or_swap σ
  rw [exteriorEmbedding, LinearMap.smul_apply, exteriorPower.toTensorPower_apply_ιMulti, hperm]
  simp [hone_swap, Function.comp_def, sub_eq_add_neg]

/-- Wedge product is a left inverse of the normalized exterior embedding. -/
@[simp] theorem wedgeOfTensor_exteriorEmbedding (w : ⋀[K]^2 V) :
    wedgeOfTensor K V (exteriorEmbedding K V w) = w := by
  have hcomp : (wedgeOfTensor K V).comp (exteriorEmbedding K V) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change wedgeOfTensor K V (exteriorEmbedding K V (exteriorPower.ιMulti K 2 v)) = _
    rw [exteriorEmbedding_ιMulti, map_smul, map_sub, wedgeOfTensor_tprod, wedgeOfTensor_tprod,
      (exteriorPower.ιMulti K 2).map_swap v (by decide : (0 : Fin 2) ≠ 1)]
    change (1 / 2 : K) • (exteriorPower.ιMulti K 2 v - -exteriorPower.ιMulti K 2 v) =
      exteriorPower.ιMulti K 2 v
    module
  exact DFunLike.congr_fun hcomp w

omit [CharZero K] in
/-- The composition in the tensor square is exactly the antisymmetrizer. -/
theorem exteriorEmbedding_wedgeOfTensor (z : TensorSquare K V) :
    exteriorEmbedding K V (wedgeOfTensor K V z) = antisymmetrizer K V z := by
  have hcomp : (exteriorEmbedding K V).comp (wedgeOfTensor K V) = antisymmetrizer K V := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change exteriorEmbedding K V (wedgeOfTensor K V (PiTensorProduct.tprod K v)) = _
    rw [wedgeOfTensor_tprod, exteriorEmbedding_ιMulti]
    simp [antisymmetrizer, tensorSwap_tprod]
  exact DFunLike.congr_fun hcomp z

theorem exteriorEmbedding_injective : Function.Injective (exteriorEmbedding K V) :=
  Function.LeftInverse.injective (wedgeOfTensor_exteriorEmbedding K V)

theorem range_exteriorEmbedding : LinearMap.range (exteriorEmbedding K V) =
    LinearMap.ker (antisymmetrizer K V - LinearMap.id) := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨w, rfl⟩
    rw [← exteriorEmbedding_wedgeOfTensor, wedgeOfTensor_exteriorEmbedding]
  · intro hz
    exact ⟨wedgeOfTensor K V z, (exteriorEmbedding_wedgeOfTensor K V z).trans hz⟩

/-- Apply the same operator in both positions of the tensor square. -/
noncomputable def tensorSquareMap (T : V →ₗ[K] V) : TensorSquare K V →ₗ[K] TensorSquare K V :=
  PiTensorProduct.map (fun _ : Fin 2 => T)

omit [CharZero K] in
theorem wedgeOfTensor_map (T : V →ₗ[K] V) (z : TensorSquare K V) :
    wedgeOfTensor K V (tensorSquareMap K V T z) = exteriorPower.map 2 T (wedgeOfTensor K V z) := by
  have hcomp : (wedgeOfTensor K V).comp (tensorSquareMap K V T) =
      (exteriorPower.map 2 T).comp (wedgeOfTensor K V) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp [tensorSquareMap, Function.comp_def]
  exact DFunLike.congr_fun hcomp z

omit [CharZero K] in
theorem exteriorEmbedding_map (T : V →ₗ[K] V) (w : ⋀[K]^2 V) :
    exteriorEmbedding K V (exteriorPower.map 2 T w) = tensorSquareMap K V T (exteriorEmbedding K V w) := by
  have hcomp : (exteriorEmbedding K V).comp (exteriorPower.map 2 T) =
      (tensorSquareMap K V T).comp (exteriorEmbedding K V) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [tensorSquareMap, exteriorEmbedding_ιMulti, Function.comp_def]
  exact DFunLike.congr_fun hcomp w

section BaseChange

variable {U ι : Type*} [AddCommGroup U] [Module ℚ U] [LinearOrder ι] [Algebra ℚ K]

/-- Base change for the exterior square, using the same ordered wedge basis
on both sides. -/
noncomputable def exteriorSquareBaseChange (b : Basis ι ℚ U) :
    (⋀[K]^2 (K ⊗[ℚ] U)) ≃ₗ[K] K ⊗[ℚ] (⋀[ℚ]^2 U) :=
  ((b.baseChange K).exteriorPower 2).equiv ((b.exteriorPower 2).baseChange K) (Equiv.refl _)

omit [CharZero K] in
@[simp] theorem exteriorSquareBaseChange_wedgeBasis (b : Basis ι ℚ U)
    (s : Set.powersetCard ι 2) :
    exteriorSquareBaseChange K b ((b.baseChange K).exteriorPower 2 s) =
      (1 : K) ⊗ₜ[ℚ] (b.exteriorPower 2 s) := by
  rw [exteriorSquareBaseChange, Basis.equiv_apply, Equiv.refl_apply, Basis.baseChange_apply]

end BaseChange

abbrev FactorWord := Fin 3 → Fin 2

variable {K V}

/-- The basis of the tensor square indexed with the label before the slot. -/
noncomputable def wordBasis (b : Basis FactorWord K V) : Basis FourfoldWord K (TensorSquare K V) :=
  (Basis.piTensorProduct (fun _ : Fin 2 => b)).reindex (Equiv.piComm fun (_ : Fin 2) (_ : Fin 3) => Fin 2)

noncomputable def wordCoordinates (b : Basis FactorWord K V) :
    TensorSquare K V ≃ₗ[K] (FourfoldWord → K) := (wordBasis b).equivFun

omit [CharZero K] in
theorem wordCoordinates_tprod (b : Basis FactorWord K V) (v : Fin 2 → V) (a : FourfoldWord) :
    wordCoordinates b (PiTensorProduct.tprod K v) a = ∏ i, b.repr (v i) (fun l => a l i) := by
  change (wordBasis b).repr (PiTensorProduct.tprod K v) a = _
  rw [wordBasis, Basis.repr_reindex_apply, Basis.piTensorProduct_repr_tprod_apply]
  rfl

omit [CharZero K] in
/-- Swapping the tensor positions is exactly the simultaneous slot swap in
the coordinate matrix used for exterior invariants. -/
theorem wordCoordinates_tensorSwap (b : Basis FactorWord K V) (z : TensorSquare K V) :
    wordCoordinates b (tensorSwap K V z) = (permutationMatrix globalSwap).mulVec (wordCoordinates b z) := by
  have hcomp : (wordCoordinates b).toLinearMap.comp (tensorSwap K V) =
      (permutationMatrix globalSwap : FourfoldMatrix K).mulVecLin.comp (wordCoordinates b).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    funext a
    change wordCoordinates b (tensorSwap K V (PiTensorProduct.tprod K v)) a =
      (permutationMatrix globalSwap).mulVec (wordCoordinates b (PiTensorProduct.tprod K v)) a
    rw [tensorSwap_tprod, wordCoordinates_tprod, permutationMatrix, Matrix.permMatrix_mulVec,
      Function.comp_apply, wordCoordinates_tprod]
    let τ : TwoSlotPerm := Equiv.swap 0 1
    change (∏ i, b.repr (v (τ i)) (fun l => a l i)) = ∏ i, b.repr (v i) (fun l => a l (τ i))
    calc
      _ = ∏ i, (fun j => b.repr (v j) (fun l => a l (τ j))) (τ i) := by
        simp [τ]
      _ = _ := Equiv.prod_comp τ (fun j => b.repr (v j) (fun l => a l (τ j)))
  exact DFunLike.congr_fun hcomp z

omit [CharZero K] in
theorem wordCoordinates_antisymmetrizer (b : Basis FactorWord K V) (z : TensorSquare K V) :
    wordCoordinates b (antisymmetrizer K V z) =
      (exteriorProjector : FourfoldMatrix K).mulVec (wordCoordinates b z) := by
  rw [exteriorProjector, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← wordCoordinates_tensorSwap]
  simp [antisymmetrizer]

/-- Extending an exterior-square endomorphism by zero on the complementary
summand gives its matrix in the ambient tensor square. -/
noncomputable def endomorphismMatrix (b : Basis FactorWord K V) (f : (⋀[K]^2 V) →ₗ[K] ⋀[K]^2 V) :
    FourfoldMatrix K :=
  LinearMap.toMatrixAlgEquiv' ((wordCoordinates b).toLinearMap.comp
    ((exteriorEmbedding K V).comp (f.comp ((wedgeOfTensor K V).comp (wordCoordinates b).symm.toLinearMap))))

theorem exteriorProjector_mul_endomorphismMatrix (b : Basis FactorWord K V)
    (f : (⋀[K]^2 V) →ₗ[K] ⋀[K]^2 V) :
    exteriorProjector * endomorphismMatrix b f = endomorphismMatrix b f := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul]
  simp only [endomorphismMatrix, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  apply LinearMap.ext
  intro a
  let w := f (wedgeOfTensor K V ((wordCoordinates b).symm a))
  change (exteriorProjector : FourfoldMatrix K).mulVec (wordCoordinates b (exteriorEmbedding K V w)) =
    wordCoordinates b (exteriorEmbedding K V w)
  rw [← wordCoordinates_antisymmetrizer, ← exteriorEmbedding_wedgeOfTensor, wedgeOfTensor_exteriorEmbedding]

theorem endomorphismMatrix_injective (b : Basis FactorWord K V) :
    Function.Injective (endomorphismMatrix b) := by
  intro f g h
  have hlin := congrArg Matrix.toLinAlgEquiv' h
  simp only [endomorphismMatrix, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hlin
  apply LinearMap.ext
  intro w
  have hw := DFunLike.congr_fun hlin (wordCoordinates b (exteriorEmbedding K V w))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    wedgeOfTensor_exteriorEmbedding] at hw
  exact exteriorEmbedding_injective K V ((wordCoordinates b).injective hw)

/-- Matrix extension of an exterior-square endomorphism, as a linear map
between the endomorphism space and the ambient matrices. -/
noncomputable def endomorphismMatrixLinear (b : Basis FactorWord K V) :
    ((⋀[K]^2 V) →ₗ[K] ⋀[K]^2 V) →ₗ[K] FourfoldMatrix K where
  toFun := endomorphismMatrix b
  map_add' f g := by
    apply Matrix.toLinAlgEquiv'.injective
    simp only [map_add, endomorphismMatrix, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    apply LinearMap.ext
    intro x
    simp
  map_smul' c f := by
    apply Matrix.toLinAlgEquiv'.injective
    simp only [map_smul, endomorphismMatrix, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    apply LinearMap.ext
    intro x
    simp

/-- The standard action on a three-factor word before taking the tensor
square. -/
def factorMatrix (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) : Matrix FactorWord FactorWord K :=
  fun a b => ∏ l, M l (a l) (b l)

noncomputable def factorAction (b : Basis FactorWord K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) : V →ₗ[K] V :=
  b.equivFun.symm.conj (factorMatrix M).mulVecLin

omit [CharZero K] in
theorem factorAction_repr (b : Basis FactorWord K V) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (x : V) (a : FactorWord) :
    b.repr (factorAction b M x) a = ∑ p : FactorWord, factorMatrix M a p * b.repr x p := by
  change b.equivFun (factorAction b M x) a = _
  rw [factorAction, LinearEquiv.conj_apply]
  change b.equivFun (b.equivFun.symm ((factorMatrix M).mulVec (b.equivFun x))) a = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [CharZero K] in
/-- The diagonal action on the actual tensor square has the same matrix as
the action used for the independent pairings. -/
theorem wordCoordinates_tensorSquareMap (b : Basis FactorWord K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (z : TensorSquare K V) :
    wordCoordinates b (tensorSquareMap K V (factorAction b M) z) =
      (tensorPower (I := Fin 2) M).mulVec (wordCoordinates b z) := by
  have hcomp : (wordCoordinates b).toLinearMap.comp (tensorSquareMap K V (factorAction b M)) =
      (tensorPower (I := Fin 2) M).mulVecLin.comp (wordCoordinates b).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    funext a
    change wordCoordinates b (tensorSquareMap K V (factorAction b M) (PiTensorProduct.tprod K v)) a =
      (tensorPower (I := Fin 2) M).mulVec (wordCoordinates b (PiTensorProduct.tprod K v)) a
    simp only [tensorSquareMap, PiTensorProduct.map_tprod, wordCoordinates_tprod,
      factorAction_repr, Matrix.mulVec, dotProduct, tensorPower, factorMatrix]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 2) (_ : Fin 3) => Fin 2) _ _ fun p => ?_
    change (∏ i, (∏ l, M l (a l i) (p i l)) * b.repr (v i) (p i)) =
      (∏ l, ∏ i, M l (a l i) (p i l)) * ∏ i, b.repr (v i) (p i)
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
  exact DFunLike.congr_fun hcomp z

omit [CharZero K] in
theorem endomorphismMatrix_mulVec (b : Basis FactorWord K V)
    (f : (⋀[K]^2 V) →ₗ[K] ⋀[K]^2 V) (z : TensorSquare K V) :
    (endomorphismMatrix b f).mulVec (wordCoordinates b z) =
      wordCoordinates b (exteriorEmbedding K V (f (wedgeOfTensor K V z))) := by
  rw [← Matrix.toLinAlgEquiv'_apply, endomorphismMatrix, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  simp

omit [CharZero K] in
/-- An intertwiner of the exterior action gives an intertwining matrix
supported in the same tensor-square model. -/
theorem endomorphismMatrix_commute (b : Basis FactorWord K V)
    (f : (⋀[K]^2 V) →ₗ[K] ⋀[K]^2 V) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (h : Commute f (exteriorPower.map 2 (factorAction b M))) :
    Commute (endomorphismMatrix b f) (tensorPower (I := Fin 2) M) := by
  show endomorphismMatrix b f * tensorPower M = tensorPower M * endomorphismMatrix b f
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_mul]
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (wordCoordinates b).surjective x
  change (endomorphismMatrix b f).mulVec ((tensorPower (I := Fin 2) M).mulVec (wordCoordinates b z)) =
    (tensorPower (I := Fin 2) M).mulVec ((endomorphismMatrix b f).mulVec (wordCoordinates b z))
  rw [← wordCoordinates_tensorSquareMap, endomorphismMatrix_mulVec, wedgeOfTensor_map,
    endomorphismMatrix_mulVec, ← wordCoordinates_tensorSquareMap, ← exteriorEmbedding_map]
  exact congrArg (fun w => wordCoordinates b (exteriorEmbedding K V w))
    (DFunLike.congr_fun h.eq (wedgeOfTensor K V z))

end Mumford.ExteriorSquare
