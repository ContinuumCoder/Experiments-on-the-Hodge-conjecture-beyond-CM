import MumfordUpstream.MumfordGaloisContraction
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-! # The semilinear tensor comparison in the split word basis -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.PowerTensorCoordinates
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 900000

private abbrev SL₂ := SL(2, ℂ)
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

private abbrev conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) : Complexification U →ₗ[ℚ] Complexification U :=
  scalarConjugate ℚ ℂ U σ

omit [Fintype ι] [LinearOrder ι] in
private theorem factorwise_on_basis (b : Basis (α × FactorWord) ℂ (Complexification U))
    (M : Fin 3 → Mat₂) (i : α) (x : FactorWord) :
    factorwiseAction b M (b (i,x)) = ∑ y : FactorWord, (∏ l, M l (y l) (x l)) • b (i,y) := by
  apply b.repr.injective
  ext ⟨j, w⟩
  rw [factorwiseAction_repr]
  by_cases h : j = i
  · subst j
    rw [Finset.sum_eq_single x]
    · simp only [map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single w]
      · simp
        rfl
      · intro y _ hy
        have hwy : (i, w) ≠ (i, y) := fun e => hy (congrArg Prod.snd e).symm
        simp [Finsupp.single_eq_of_ne hwy]
      · simp
    · intro y _ hy
      have hxy : (i, y) ≠ (i, x) := fun e => hy (congrArg Prod.snd e)
      simp [Finsupp.single_eq_of_ne hxy]
    · simp
  · simp only [map_sum, Finsupp.finsetSum_apply]
    have hi (y : FactorWord) : (j, y) ≠ (i, x) := fun e => h (congrArg Prod.fst e)
    have hi' (y : FactorWord) : (j, w) ≠ (i, y) := fun e => h (congrArg Prod.fst e)
    simp [Finsupp.single_eq_of_ne (hi _), Finsupp.single_eq_of_ne (hi' _)]

private def relabelWord (π : Equiv.Perm (Fin 3)) : FactorWord ≃ FactorWord where
  toFun w := w ∘ π.symm
  invFun w := w ∘ π
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private def transportedCoefficients (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3)) (M : Fin 3 → Mat₂) : Fin 3 → Mat₂ :=
  fun j => σ.toRingHom.mapMatrix (M (π.symm j))

private theorem relabeled_product (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3))
    (M : Fin 3 → Mat₂) (x y : FactorWord) :
    σ (∏ i, (M i) (y i) (x i)) =
      ∏ j, (transportedCoefficients σ π M j) ((relabelWord π y) j) ((relabelWord π x) j) := by
  rw [map_prod]
  exact Fintype.prod_equiv π _ _ (fun i => by simp [transportedCoefficients, relabelWord])

omit [Fintype ι] [LinearOrder ι] in
private theorem conjugate_factorwise_ungauged (b : Basis (α × FactorWord) ℂ (Complexification U))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3)) (P M N : Fin 3 → Mat₂) (c : ℂ)
    (hWord : ∀ i w, conjugate σ (b (i,w)) = c • factorwiseAction b P (b (i,relabelWord π w)))
    (hMat : ∀ j, N j * P j = P j * transportedCoefficients σ π M j)
    (i : α) (x : FactorWord) :
    conjugate σ (factorwiseAction b M (b (i,x))) = factorwiseAction b N (conjugate σ (b (i,x))) := by
  rw [factorwise_on_basis, map_sum, hWord, map_smul]
  simp only [scalarConjugate_smul, hWord]
  have hSwap : (factorwiseAction b N).comp (factorwiseAction b P) =
      (factorwiseAction b P).comp (factorwiseAction b (transportedCoefficients σ π M)) := by
    rw [← factorwiseAction_mul, ← factorwiseAction_mul]
    exact congrArg (factorwiseAction b) (funext hMat)
  have h := LinearMap.congr_fun hSwap (b (i,relabelWord π x))
  simp only [LinearMap.comp_apply] at h
  rw [h, factorwise_on_basis, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (relabelWord π) _ _ fun y => ?_
  rw [map_smul, smul_comm, relabeled_product]

omit [Fintype ι] [LinearOrder ι] in
private theorem conjugate_factorwise (b : Basis (α × FactorWord) ℂ (Complexification U))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 3)) (P M N : Fin 3 → Mat₂) (c : ℂ)
    (hWord : ∀ i w, conjugate σ (b (i,w)) = c • factorwiseAction b P (b (i,relabelWord π w)))
    (hMat : ∀ j, N j * P j = P j * transportedCoefficients σ π M j) (v : Complexification U) :
    conjugate σ (factorwiseAction b M v) = factorwiseAction b N (conjugate σ v) := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, scalarConjugate_smul, conjugate_factorwise_ungauged b σ π P M N c hWord hMat]

omit [Fintype ι] [LinearOrder ι] in
private theorem rational_coordinate (b₀ : Basis ι ℚ U) (σ : ℂ ≃ₐ[ℚ] ℂ) (v : Complexification U) (i : ι) :
    (b₀.baseChange ℂ).repr (conjugate σ v) i = σ ((b₀.baseChange ℂ).repr v i) := by
  induction v using TensorProduct.inductionOn with
  | tmul z u => simp [Basis.baseChange_repr_tmul, Algebra.smul_def]
  | add v w hv hw => simp [hv, hw]

/-- The semilinear word-basis identity with independent factor gauges
implies the exact rational-matrix transport required by the Hodge-group
contraction. A common scalar in the word-basis transport cancels. -/
theorem splitTensorSemilinearCoordinates (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3)) (P : Fin 3 → SL₂) (c : ℂ)
    (hWord : ∀ i w, conjugate σ (b (i,w)) =
      c • factorwiseAction b (fun l => (P l).val) (b (i,w ∘ π.symm))) (g : Fin 3 → SL₂) :
    endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation b (transportSplitTensor σ π P g)).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ) (tensorStandardRepresentation b g).toLinearMap) := by
  ext i j
  let M : Fin 3 → Mat₂ := fun l => (g l).val
  let D : Fin 3 → Mat₂ := fun l => (P l).val
  let N : Fin 3 → Mat₂ := fun l => (transportSplitTensor σ π P g l).val
  have hN (l : Fin 3) : N l * D l = D l * transportedCoefficients σ π M l := by
    let a := SpecialLinearGroup.map σ.toRingHom (g (π.symm l))
    exact congrArg (fun A : SL₂ => A.val) (show P l * a * (P l)⁻¹ * P l = P l * a by simp [mul_assoc])
  have h := conjugate_factorwise b σ π D M N c hWord hN ((b₀.baseChange ℂ) j)
  have hj : conjugate σ ((b₀.baseChange ℂ) j) = (b₀.baseChange ℂ) j := by
    rw [Basis.baseChange_apply, scalarConjugate_tmul, map_one]
  rw [hj] at h
  change (b₀.baseChange ℂ).repr (factorwiseAction b N ((b₀.baseChange ℂ) j)) i =
    σ ((b₀.baseChange ℂ).repr (factorwiseAction b M ((b₀.baseChange ℂ) j)) i)
  rw [← h, rational_coordinate]

omit [Fintype ι] [LinearOrder ι] in
/-- In the split word comparison, scalar conjugation intertwines the
standard action with the conjugate matrices in the transported factors. -/
theorem scalarConjugate_tensorStandard
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (π : Equiv.Perm (Fin 3)) (P : Fin 3 → SL₂) (c : ℂ)
    (hWord : ∀ i w, scalarConjugate ℚ ℂ U σ (b (i,w)) =
      c • factorwiseAction b (fun l => (P l).val) (b (i,w ∘ π.symm)))
    (g : Fin 3 → SL₂) (v : Complexification U) :
    scalarConjugate ℚ ℂ U σ ((tensorStandardRepresentation b g) v) =
      tensorStandardRepresentation b (transportSplitTensor σ π P g) (scalarConjugate ℚ ℂ U σ v) := by
  let M : Fin 3 → Mat₂ := fun l => (g l).val
  let D : Fin 3 → Mat₂ := fun l => (P l).val
  let N : Fin 3 → Mat₂ := fun l => (transportSplitTensor σ π P g l).val
  have hN (l : Fin 3) : N l * D l = D l * transportedCoefficients σ π M l := by
    let a := SpecialLinearGroup.map σ.toRingHom (g (π.symm l))
    exact congrArg (fun A : SL₂ => A.val) (show P l * a * (P l)⁻¹ * P l = P l * a by simp [mul_assoc])
  exact conjugate_factorwise b σ π D M N c hWord hN v

#print axioms splitTensorSemilinearCoordinates
#print axioms scalarConjugate_tensorStandard

end

end Mumford.HodgeCircle
