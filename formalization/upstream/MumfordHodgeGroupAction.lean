import Mumford.AdjointFactors
import Mumford.PowerTensorCoordinates
import MumfordUpstream.HodgeStabilizer

/-! # The split standard action in the rational algebraic Hodge group -/

namespace Mumford.HodgeCircle

open Module Mumford.AdjointFactors Mumford.PowerTensorCoordinates
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

/-- The actual preimage of the rational algebraic Hodge group under the
three-factor standard representation on degree one. -/
def splitStandardPreimage (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) : Subgroup (Fin 3 → SL(2, ℂ)) :=
  (rationalAlgebraicHodgeGroup H b₀).comap (tensorStandardRepresentation b)

private def activeCircleDiagonal (z : ℂˣ) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.diag2 z (Units.ne_zero z)

private def activeCircleFactor (active : Fin 3) (z : ℂˣ) : Fin 3 → SL(2, ℂ) :=
  Pi.mulSingle active (activeCircleDiagonal z)

private theorem activeCircleFactor_val (active : Fin 3) (z : ℂˣ) (l : Fin 3) :
    (activeCircleFactor active z l).val = Matrix.diagonal (fun j : Fin 2 =>
      if l = active then (if j = 0 then (z : ℂ) else ↑z⁻¹) else 1) := by
  by_cases h : l = active
  · subst l
    rw [activeCircleFactor, Pi.mulSingle_eq_same, activeCircleDiagonal, Matrix.SpecialLinearGroup.diag2_coe]
    apply congrArg Matrix.diagonal
    funext j
    fin_cases j <;> simp
  · rw [activeCircleFactor, Pi.mulSingle_eq_of_ne h]
    simp [h]

theorem tensorStandardRepresentation_active_eq_weightOneEquiv
    (H : WeightOneHodgeStructure U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0))) (z : ℂˣ) :
    tensorStandardRepresentation b (activeCircleFactor active z) = weightOneEquiv H z := by
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  rintro ⟨i, x⟩
  change factorwiseAction b (fun l => (activeCircleFactor active z l).val) (b (i, x)) =
    weightOneAction H z (b (i, x))
  simp_rw [activeCircleFactor_val]
  rw [factorwiseAction_diagonal_basis, weightOneAction_of_type H z _ _ (hBasis i x)]
  have hprod : (∏ l : Fin 3, if l = active then if x l = 0 then (z : ℂ) else ↑z⁻¹ else 1) =
      (if x active = 0 then (z : ℂ) else ↑z⁻¹) := by
    rw [Finset.prod_eq_single active]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  rw [hprod]
  by_cases hx : x active = 0 <;> simp [hx, SignSwitch.CM.signValue]

private theorem activeCircleDiagonal_two_projective_ne_one :
    (QuotientGroup.mk (activeCircleDiagonal (Units.mk0 (2 : ℂ) (by norm_num))) : PSL(2, ℂ)) ≠ 1 := by
  intro h
  let D := activeCircleDiagonal (Units.mk0 (2 : ℂ) (by norm_num))
  let U : SL(2, ℂ) := Matrix.SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) 1
  have hc : D ∈ Subgroup.center SL(2, ℂ) := (QuotientGroup.eq_one_iff _).mp h
  have hval := congrArg (fun A : SL(2, ℂ) => A.val 0 1) (Subgroup.mem_center_iff.mp hc U)
  change (U.val * D.val) 0 1 = (D.val * U.val) 0 1 at hval
  norm_num [D, U, activeCircleDiagonal, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_diagonal, Matrix.diagonal_mul] at hval

/-- The Hodge circle supplies a nontrivial element lying on the single
active adjoint factor, for a basis with the prescribed Hodge types. -/
theorem exists_active_adjoint_of_typedBasis (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0))) :
    ∃ a : PSL(2, ℂ), a ≠ 1 ∧
      Pi.mulSingle active a ∈ (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ) := by
  letI := H.finiteDimensional
  let z := Units.mk0 (2 : ℂ) (by norm_num)
  refine ⟨QuotientGroup.mk (activeCircleDiagonal z), activeCircleDiagonal_two_projective_ne_one,
    activeCircleFactor active z, ?_, ?_⟩
  · change tensorStandardRepresentation b (activeCircleFactor active z) ∈ rationalAlgebraicHodgeGroup H b₀
    rw [tensorStandardRepresentation_active_eq_weightOneEquiv H b active hBasis]
    exact weightOneEquiv_mem_rationalAlgebraicHodgeGroup H b₀ z
  · funext l
    change (QuotientGroup.mk (activeCircleFactor active z l) : PSL(2, ℂ)) = _
    by_cases hl : l = active
    · subst l
      simp [projectiveProduct, activeCircleFactor]
    · rw [activeCircleFactor, Pi.mulSingle_eq_of_ne hl, Pi.mulSingle_eq_of_ne hl]
      exact (QuotientGroup.mk' _).map_one

omit [Fintype ι] [LinearOrder ι] in
/-- The active-factor argument supplies membership for the actual standard
operators in the algebraic Hodge group, once its adjoint projection and
Galois transport are specified. -/
theorem tensorStandardRepresentation_mem_hodge_group_of_active
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hproj : let G := (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ)
      Function.Surjective (fun g : G => g.val active))
    (hActive : ∃ a : PSL(2, ℂ), a ≠ 1 ∧
      Pi.mulSingle active a ∈ (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ))
    (hTransport : let G := (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ)
      ∀ i, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → PSL(2, ℂ) ≃* PSL(2, ℂ)), σ active = i ∧
        ∀ v ∈ G, (fun j => e j (v (σ.symm j))) ∈ G)
    (g : Fin 3 → SL(2, ℂ)) : tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ := by
  change g ∈ splitStandardPreimage H b₀ b
  rw [three_standard_factors_of_active (splitStandardPreimage H b₀ b) active hproj hActive hTransport]
  exact Subgroup.mem_top g

/-- A Hodge-typed tensor basis supplies the active element. The split
standard operators then belong to the Hodge group under the adjoint
projection and transport hypotheses. -/
theorem tensorStandardRepresentation_mem_hodge_group_of_typedBasis
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (hproj : let G := (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ)
      Function.Surjective (fun g : G => g.val active))
    (hTransport : let G := (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ)
      ∀ i, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → PSL(2, ℂ) ≃* PSL(2, ℂ)), σ active = i ∧
        ∀ v ∈ G, (fun j => e j (v (σ.symm j))) ∈ G)
    (g : Fin 3 → SL(2, ℂ)) : tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ :=
  tensorStandardRepresentation_mem_hodge_group_of_active H b₀ b active hproj
    (exists_active_adjoint_of_typedBasis H b₀ b active hBasis) hTransport g

#print axioms tensorStandardRepresentation_mem_hodge_group_of_active
#print axioms exists_active_adjoint_of_typedBasis
#print axioms tensorStandardRepresentation_mem_hodge_group_of_typedBasis

end

end Mumford.HodgeCircle
