import MumfordUpstream.MumfordActiveLineBasis
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The two eigenspaces of a nontrivial Hodge-circle value recover the
weight-one Hodge types in the same cohomology. -/

namespace Mumford.HodgeCircle

open Module Matrix Mumford.PowerTensorCoordinates Mumford.AbelianPowerHodge
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- If the two circle characters are distinct, the corresponding
eigenspaces are exactly the two actual Hodge subspaces. -/
theorem mem_signSubspace_of_weightOne_eigenvector
    (H : WeightOneHodgeStructure U) (z : ℂˣ) (hz : (z : ℂ) ≠ ↑z⁻¹)
    (ε : Bool) (v : Complexification U)
    (hv : weightOneAction H z v = (↑(z ^ SignSwitch.CM.signValue ε) : ℂ) • v) :
    v ∈ H.signSubspace ε := by
  have ht : v ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add, weightOneAction_of_type H z true x hx, weightOneAction_of_type H z false y hy] at hv
  simp only [SignSwitch.CM.signValue, Bool.false_eq_true, ite_false, ite_true, _root_.zpow_neg_one, zpow_one, smul_add] at hv
  cases ε
  · simp only [Bool.false_eq_true, ite_false, _root_.zpow_neg_one] at hv
    have he := add_right_cancel (by exact hv : (z : ℂ) • x + (↑z⁻¹ : ℂ) • y = (↑z⁻¹ : ℂ) • x + (↑z⁻¹ : ℂ) • y)
    have hzero : ((z : ℂ) - (↑z⁻¹ : ℂ)) • x = 0 := by rw [sub_smul, he, sub_self]
    have hx0 := (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz)
    change x + y ∈ H.antiholomorphic
    simpa [hx0] using hy
  · simp only [ite_true, zpow_one] at hv
    have he := add_left_cancel (by exact hv : (z : ℂ) • x + (↑z⁻¹ : ℂ) • y = (z : ℂ) • x + (z : ℂ) • y)
    have hzero : ((↑z⁻¹ : ℂ) - (z : ℂ)) • y = 0 := by rw [sub_smul, he, sub_self]
    have hy0 := (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz.symm)
    change x + y ∈ H.holomorphic
    simpa [hy0] using hx

#print axioms mem_signSubspace_of_weightOne_eigenvector

/-- A single nontrivial value of the original Hodge circle on its split
active factor suffices to supply the typed gauge. The two matrix columns
are the eigenlines of that value on the original two-dimensional factor. -/
theorem exists_typed_gauge_of_active_circle_value
    (H : WeightOneHodgeStructure U) (b : Basis FactorWord ℂ (Complexification U))
    (active : Fin 3) (z : ℂˣ) (hz : (z : ℂ) ≠ ↑z⁻¹)
    (C M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0)
    (hAction : weightOneAction H z = factorwiseAction (singleWordBasis b) (oneFactorMatrix active C))
    (hDiag : C * M = M * Matrix.diagonal (fun j => if j = 0 then (z : ℂ) else ↑z⁻¹)) :
    ∃ q : Fin 3 → SL(2, ℂ), ∀ w : FactorWord,
      (tensorStandardRepresentation (singleWordBasis b) q) (b w) ∈ H.signSubspace (decide (w active = 0)) := by
  apply exists_typed_gauge_of_active_columns H b active M hM
  intro w
  apply mem_signSubspace_of_weightOne_eigenvector H z hz
  have hComp : (fun j => oneFactorMatrix active C j * oneFactorMatrix active M j) =
      oneFactorMatrix active (C * M) := by
    funext j
    by_cases he : active = j <;> simp [oneFactorMatrix, he]
  rw [← oneFactorMatrix_apply_basis, hAction, ← LinearMap.comp_apply, ← factorwiseAction_mul, hComp,
    hDiag, oneFactorMatrix_apply_basis, oneFactorMatrix_apply_basis, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, smul_smul, mul_comm]
  by_cases he : w active = 0
  · simp [he, SignSwitch.CM.signValue]
  · simp [he, SignSwitch.CM.signValue]

#print axioms exists_typed_gauge_of_active_circle_value

/-- At the value `i`, a trace-zero determinant-one active standard has
the two required eigenlines. Thus the typed gauge follows directly from
the original Hodge-circle comparison at this single value. -/
theorem exists_typed_gauge_of_active_weil_operator
    (H : WeightOneHodgeStructure U) (b : Basis FactorWord ℂ (Complexification U))
    (active : Fin 3) (C : Matrix (Fin 2) (Fin 2) ℂ) (hTr : C.trace = 0) (hDet : C.det = 1)
    (hAction : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis b) (oneFactorMatrix active C)) :
    ∃ q : Fin 3 → SL(2, ℂ), ∀ w : FactorWord,
      (tensorStandardRepresentation (singleWordBasis b) q) (b w) ∈ H.signSubspace (decide (w active = 0)) := by
  let z := Units.mk0 Complex.I Complex.I_ne_zero
  have hzNeg : (↑z⁻¹ : ℂ) = -Complex.I := by simp [z]
  have hz : (z : ℂ) ≠ ↑z⁻¹ := by
    rw [hzNeg]
    intro h
    have he := congrArg Complex.im h
    norm_num [z] at he
  let μ (j : Fin 2) := if j = 0 then (z : ℂ) else ↑z⁻¹
  let f : Module.End ℂ (Fin 2 → ℂ) := C.toLin'
  have he (j : Fin 2) : f.HasEigenvalue (μ j) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    change Polynomial.IsRoot C.toLin'.charpoly (μ j)
    rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two, hTr, hDet]
    fin_cases j <;> simp [Polynomial.IsRoot, μ, z, hzNeg, Complex.I_sq]
  choose v hv using fun j => (he j).exists_hasEigenvector
  have hμ : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => v j i
  have hli : LinearIndependent ℂ M.col := f.eigenvectors_linearIndependent' μ hμ v hv
  have hM : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).1 (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero
  have hDiag : C * M = M * Matrix.diagonal μ := by
    ext i j
    have h := congrFun (hv j).apply_eq_smul i
    change (C.mulVec (v j)) i = _ at h
    rw [Matrix.mul_diagonal]
    simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
  exact exists_typed_gauge_of_active_circle_value H b active z hz C M hM hAction hDiag

#print axioms exists_typed_gauge_of_active_weil_operator

private theorem weightOneAction_i_square (H : WeightOneHodgeStructure U) (v : Complexification U) :
    let z := Units.mk0 Complex.I Complex.I_ne_zero
    weightOneAction H z (weightOneAction H z v) = -v := by
  let z := Units.mk0 Complex.I Complex.I_ne_zero
  have ht : v ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ht
  change weightOneAction H z (weightOneAction H z (x+y)) = -(x+y)
  have hpart (ε : Bool) (u : Complexification U) (hu : u ∈ H.signSubspace ε) :
      weightOneAction H z (weightOneAction H z u) = -u := by
    rw [weightOneAction_of_type H z ε u hu, map_smul, weightOneAction_of_type H z ε u hu, smul_smul]
    rw [show (↑(z ^ SignSwitch.CM.signValue ε) : ℂ) * ↑(z ^ SignSwitch.CM.signValue ε) = -1 by
      cases ε <;> simp [z, SignSwitch.CM.signValue, ← pow_two, Complex.I_sq]]
    simp
  rw [map_add, map_add, hpart true x hx, hpart false y hy, neg_add]

/-- The original active matrix of the Weil operator is determinant one.
Its trace and both Hodge lines follow from that one actual comparison. -/
theorem exists_typed_gauge_of_active_SL2_weil_operator
    (H : WeightOneHodgeStructure U) (b : Basis FactorWord ℂ (Complexification U))
    (active : Fin 3) (C : SL(2, ℂ))
    (hAction : weightOneAction H (Units.mk0 Complex.I Complex.I_ne_zero) =
      factorwiseAction (singleWordBasis b) (oneFactorMatrix active C.val)) :
    ∃ q : Fin 3 → SL(2, ℂ), ∀ w : FactorWord,
      (tensorStandardRepresentation (singleWordBasis b) q) (b w) ∈ H.signSubspace (decide (w active = 0)) := by
  let M := C.val
  have hDet : M.det = 1 := C.property
  have hs : M * M = -1 := by
    have hComp : (fun j => oneFactorMatrix active M j * oneFactorMatrix active M j) =
        oneFactorMatrix active (M * M) := by
      funext j
      by_cases h : active = j <;> simp [oneFactorMatrix, h]
    ext i j
    let w : FactorWord := fun _ => j
    have hv := weightOneAction_i_square H (b w)
    change weightOneAction H _ (weightOneAction H _ (b w)) = -(b w) at hv
    rw [hAction, ← LinearMap.comp_apply, ← factorwiseAction_mul, hComp] at hv
    have he := congrArg (fun v => b.repr v (Function.update w active i)) hv
    rw [oneFactorMatrix_basis_coordinate, map_neg, Finsupp.neg_apply, Basis.repr_self, Finsupp.single_apply] at he
    change (M * M) i j = (-1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    by_cases h : i = j
    · subst i
      have hw : Function.update w active j = w := by simp [w]
      simpa [hw] using he
    · have hw : w ≠ Function.update w active i := by
        intro hh
        exact (Ne.symm h) (by simpa [w] using congrFun hh active)
      simpa [hw, Matrix.one_apply, h] using he
  have hCH : M * M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = M.trace • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two] <;> ring
  rw [hs, hDet, one_smul, neg_add_cancel] at hCH
  have hM : M ≠ 0 := fun h => by rw [h, Matrix.det_zero] at hDet; exact zero_ne_one hDet
  have hTr : M.trace = 0 := (smul_eq_zero.mp hCH.symm).resolve_right hM
  exact exists_typed_gauge_of_active_weil_operator H b active M hTr hDet hAction

#print axioms exists_typed_gauge_of_active_SL2_weil_operator

end

end Mumford.HodgeCircle
