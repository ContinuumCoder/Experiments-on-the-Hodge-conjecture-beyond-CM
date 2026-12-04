import MumfordUpstream.MumfordActiveContraction
import MumfordUpstream.WeightOneRealCoordinates
import Mumford.AntidiagonalGauge

/-! # Real conjugation with an arbitrary split-factor gauge -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.PowerTensorCoordinates Mumford.RankOneTorusContraction Mumford.AntidiagonalGauge
open Mumford.AdjointFactors
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev SL₂ := SL(2, ℂ)
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
private def twoUnit : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

private def activeMatrix (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U))
    (active : Fin 3) (a : SL₂) : Matrix ι ι ℂ :=
  endomorphismMatrix (b₀.baseChange ℂ) (tensorStandardRepresentation b (Pi.mulSingle active a)).toLinearMap

set_option backward.isDefEq.respectTransparency true in
omit [Fintype ι] [LinearOrder ι] in
private theorem act_repr (b : Basis (α × FactorWord) ℂ (Complexification U))
    (active : Fin 3) (a : SL₂) (i : α) (r c : Fin 2) :
    b.repr (tensorStandardRepresentation b (Pi.mulSingle active a) (b (i, Pi.single active c)))
      (i, Pi.single active r) = a.val r c := by
  let y : FactorWord := Pi.single active c
  let x : FactorWord := Pi.single active r
  change b.repr ((tensorStandardRepresentation b (Pi.mulSingle active a)).toLinearMap (b (i, y))) (i, x) = _
  simp only [tensorStandardRepresentation, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [factorwiseAction_repr, Finset.sum_eq_single y]
  · change (∏ l : Fin 3, ((Pi.mulSingle active a : Fin 3 → SL₂) l).val (x l) (y l)) *
      b.repr (b (i, y)) (i, y) = _
    rw [Basis.repr_self, Finsupp.single_eq_same, mul_one, Finset.prod_eq_single active]
    · simp [x, y]
    · intro l _ hl
      simp [x, y, Pi.mulSingle_eq_of_ne hl, Pi.single_eq_of_ne hl]
    · simp
  · intro k _ hk
    have hky : (i, k) ≠ (i, y) := fun h => hk (congrArg Prod.snd h)
    rw [Basis.repr_self, Finsupp.single_eq_of_ne hky, mul_zero]
  · simp

omit [Fintype ι] [LinearOrder ι] in
private theorem activeMatrix_injective [Nonempty α] (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3) :
    Function.Injective (activeMatrix b₀ b active) := by
  intro a c hac
  have hOp : (tensorStandardRepresentation b (Pi.mulSingle active a)).toLinearMap =
      (tensorStandardRepresentation b (Pi.mulSingle active c)).toLinearMap := by
    apply (b₀.baseChange ℂ).ext
    intro j
    apply (b₀.baseChange ℂ).repr.injective
    ext i
    exact congrArg (fun A : Matrix ι ι ℂ => A i j) hac
  let i : α := Classical.choice inferInstance
  apply Subtype.ext
  ext r j
  rw [← act_repr b active a i r j, ← act_repr b active c i r j]
  exact congrArg (fun f : Module.End ℂ (Complexification U) =>
    b.repr (f (b (i, Pi.single active j))) (i, Pi.single active r)) hOp

private theorem conjugate_matrix_exists (P : Mat₂) (hP : IsUnit P.det) (a : SL₂) :
    ∃ c : SL₂, c.val * P = P * (starRingEnd ℂ).mapMatrix a.val := by
  obtain ⟨W, rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  let S := SpecialLinearGroup.map (starRingEnd ℂ) a
  have hprod : (↑W : Mat₂).det * (↑W⁻¹ : Mat₂).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  let c : SL₂ := ⟨(↑W : Mat₂) * S.val * (↑W⁻¹ : Mat₂), by
    rw [Matrix.det_mul, Matrix.det_mul, S.det_coe, mul_one, hprod]⟩
  refine ⟨c, ?_⟩
  have hInv : (↑W⁻¹ : Mat₂) * (↑W : Mat₂) = 1 := Units.inv_mul W
  change (↑W : Mat₂) * S.val * (↑W⁻¹ : Mat₂) * (↑W : Mat₂) = (↑W : Mat₂) * S.val
  rw [mul_assoc ((↑W : Mat₂) * S.val), hInv, mul_one]

/-- An arbitrary invertible real-conjugation gauge suffices in the actual
Hodge preimage. The equation at the parameter 2 follows from actual
weight-one conjugation, so no line-swapping property of the gauge is assumed. -/
theorem activeConjugate_mem_of_semilinearGauge [Nonempty α] (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (P : Mat₂) (hUnit : IsUnit P.det)
    (hCompare : ∀ (a c : SL₂), c.val * P = P * (starRingEnd ℂ).mapMatrix a.val →
      ∀ i j, activeMatrix b₀ b active c i j = star (activeMatrix b₀ b active a i j))
    (a : SL₂) (ha : Pi.mulSingle active a ∈ splitStandardPreimage H b₀ b) :
    Pi.mulSingle active (conjugateAndSwap a) ∈ splitStandardPreimage H b₀ b := by
  let := H.finiteDimensional
  let G := supportedGroup (splitStandardPreimage H b₀ b) active
  have hDiag (z : ℂˣ) : tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) =
      weightOneEquiv H z := tensorStandardRepresentation_active_eq_weightOneEquiv H b active hBasis z
  have hT (z : ℂˣ) : diagonalUnit z ∈ G := by
    change tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) ∈ rationalAlgebraicHodgeGroup H b₀
    rw [hDiag]
    exact weightOneEquiv_mem_rationalAlgebraicHodgeGroup H b₀ z
  have hInter : P * (diagonalUnit twoUnit).val = (diagonalUnit twoUnit⁻¹).val * P := by
    obtain ⟨c, hc⟩ := conjugate_matrix_exists P hUnit (diagonalUnit twoUnit)
    have hc' : c = diagonalUnit twoUnit⁻¹ := by
      apply activeMatrix_injective b₀ b active
      ext i j
      rw [hCompare _ _ hc]
      symm
      unfold activeMatrix
      rw [hDiag, hDiag]
      exact weightOneAction_real_parameter_matrix H b₀ twoUnit (by simp [twoUnit]) i j
    rw [hc'] at hc
    have hs : (starRingEnd ℂ).mapMatrix (diagonalUnit twoUnit).val = (diagonalUnit twoUnit).val := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.diag2_coe', twoUnit, map_ofNat]
    rw [hs] at hc
    exact hc.symm
  have hReal : ∀ x ∈ G, ∃ c ∈ G, c.val * P = P * (starRingEnd ℂ).mapMatrix x.val := by
    intro x hx
    obtain ⟨c, hc⟩ := conjugate_matrix_exists P hUnit x
    refine ⟨c, ?_, hc⟩
    change tensorStandardRepresentation b (Pi.mulSingle active c) ∈ rationalAlgebraicHodgeGroup H b₀
    change tensorStandardRepresentation b (Pi.mulSingle active x) ∈ rationalAlgebraicHodgeGroup H b₀ at hx
    exact rationalAlgebraicHodgeGroup_mem_of_galois_matrix H b₀
      (Complex.conjAe.restrictScalars ℚ) (hCompare x c hc) hx
  exact normalized_conjugation_mem G P hUnit hInter hT hReal a ha

#print axioms activeConjugate_mem_of_semilinearGauge

end

end Mumford.HodgeCircle
