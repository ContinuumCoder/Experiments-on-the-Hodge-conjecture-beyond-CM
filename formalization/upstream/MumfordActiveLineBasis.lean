import MumfordUpstream.CubicFactorSemilinearity

/-! Adapting the arithmetic word basis to the two Hodge lines at the
active real embedding. -/

namespace Mumford.HodgeCircle

open Module Matrix Mumford.PowerTensorCoordinates Mumford.AbelianPowerHodge
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private theorem update_eq_of_other_entries (w y : FactorWord) (l : Fin 3)
    (h : ∀ j ≠ l, y j = w j) : Function.update w l (y l) = y := by
  funext j
  by_cases h' : j = l
  · subst j; simp
  · simp [Function.update_of_ne h', h j h']

/-- A split matrix acting at the active label changes only that index of
the standard tensor word, with the entries of its ordinary matrix column. -/
theorem oneFactorMatrix_apply_basis (b : Basis FactorWord ℂ (Complexification U))
    (l : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (w : FactorWord) :
    factorwiseAction (singleWordBasis b) (oneFactorMatrix l M) (b w) =
      ∑ j : Fin 2, M j (w l) • b (Function.update w l j) := by
  apply b.repr.injective
  ext y
  have h := factorwiseAction_repr (singleWordBasis b) (oneFactorMatrix l M) (b w) PUnit.unit y
  change b.repr (factorwiseAction (singleWordBasis b) (oneFactorMatrix l M) (b w)) y =
    ∑ x : FactorWord, (∏ j, oneFactorMatrix l M j (y j) (x j)) * b.repr (b w) x at h
  rw [h, b.repr_self]
  simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul]
  classical
  by_cases hSame : ∀ j ≠ l, y j = w j
  · have hp : (∏ j, oneFactorMatrix l M j (y j) (w j)) = M (y l) (w l) := by
      rw [Finset.prod_eq_single l]
      · simp [oneFactorMatrix]
      · intro j _ hj
        rw [hSame j hj]
        simp [oneFactorMatrix, Ne.symm hj]
      · simp
    rw [hp, Finset.sum_eq_single (y l)]
    · rw [update_eq_of_other_entries w y l hSame]
      simp
    · intro j _ hj
      have hne : Function.update w l j ≠ y := by
        intro hv
        have he := congrFun hv l
        exact hj (by simpa using he)
      simp [hne]
    · simp
  · push Not at hSame
    obtain ⟨j,hjl,hjw⟩ := hSame
    have hp : (∏ k, oneFactorMatrix l M k (y k) (w k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [oneFactorMatrix, Ne.symm hjl, Matrix.one_apply_ne hjw]
    rw [hp]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : Function.update w l k ≠ y := by
      intro hv
      exact hjw ((congrFun hv j).symm.trans (Function.update_of_ne hjl k w))
    simp [hne]

/-- Two independent active lines give the determinant-one typed gauge.
The Hodge-type input is expressed on their two original column vectors,
with the other two standard indices held fixed. -/
theorem exists_typed_gauge_of_active_columns
    (H : WeightOneHodgeStructure U) (b : Basis FactorWord ℂ (Complexification U))
    (active : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (hCols : ∀ w : FactorWord, (∑ j : Fin 2, M j (w active) • b (Function.update w active j)) ∈
      H.signSubspace (decide (w active = 0))) :
    ∃ q : Fin 3 → SL(2, ℂ), ∀ w : FactorWord,
      (tensorStandardRepresentation (singleWordBasis b) q) (b w) ∈ H.signSubspace (decide (w active = 0)) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (n := 2) (by decide)
  let Q : SL(2, ℂ) := ⟨a • M, by simpa [Matrix.det_smul, ha] using inv_mul_cancel₀ hM⟩
  let q : Fin 3 → SL(2, ℂ) := Pi.mulSingle active Q
  refine ⟨q, fun w => ?_⟩
  change factorwiseAction (singleWordBasis b) (fun l => (q l).val) (b w) ∈ _
  have hMatrix : (fun l => (q l).val) = oneFactorMatrix active (a • M) := by
    funext l
    by_cases h : l = active
    · subst l
      change ((Pi.mulSingle active Q : Fin 3 → SL(2, ℂ)) active).val = _
      rw [Pi.mulSingle_eq_same]
      simp [Q, oneFactorMatrix]
    · simp [q, oneFactorMatrix, h, Ne.symm h]
  rw [hMatrix, oneFactorMatrix_apply_basis]
  have hv : (∑ j : Fin 2, (a • M) j (w active) • b (Function.update w active j)) =
      a • ∑ j : Fin 2, M j (w active) • b (Function.update w active j) := by
    rw [Finset.smul_sum]
    simp [smul_smul]
  rw [hv]
  exact (H.signSubspace _).smul_mem a (hCols w)

#print axioms oneFactorMatrix_apply_basis
#print axioms exists_typed_gauge_of_active_columns

/-- The active matrix is recovered entry by entry from its action on a
single tensor-word column with the other indices fixed. -/
theorem oneFactorMatrix_basis_coordinate (b : Basis FactorWord ℂ (Complexification U))
    (l : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) (w : FactorWord) (i : Fin 2) :
    b.repr (factorwiseAction (singleWordBasis b) (oneFactorMatrix l M) (b w)) (Function.update w l i) =
      M i (w l) := by
  rw [oneFactorMatrix_apply_basis]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Function.update w l j ≠ Function.update w l i := by
      intro h
      exact hji (by simpa using congrFun h l)
    simp [hne]
  · simp

#print axioms oneFactorMatrix_basis_coordinate

end

end Mumford.HodgeCircle
