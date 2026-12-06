import MumfordUpstream.ProjectiveFourfoldNativePolarization
import MumfordUpstream.PrimitiveMiddleFourStrictPairing

/-! The two signs of the primitive fourfold cup form relevant to the odd restriction. -/

namespace Mumford.Betti

open MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500

theorem primitiveMiddleFourPhase_threeOne : primitiveMiddleFourPhase ⟨(3,1),rfl⟩ = -1 := by
  norm_num [primitiveMiddleFourPhase, rotationCharacter, pow_succ, Complex.I_mul_I]

/-- One rational normalization gives the opposite signs on type `(3,1)`
and type `(2,2)` inside the primitive fourth cohomology. -/
theorem fubiniStudy_primitiveFourfoldBettiSigns (W : Variety)
    (hW : W.complexDimension = 4) :
    let scale := (fubiniStudyTopDegreeQ W 3 hW.symm)⁻¹
    scale ≠ 0 ∧
      let B : LinearMap.BilinForm ℚ (W.rationalCohomology 4) := scale • pairingLinear W 4 4 (by rw [hW])
      let H := projectiveBettiPure W 4 (by decide)
      let L := (rationalLefschetzCup W (fubiniStudyClassQ W) 4).baseChange ℂ
      (∀ x ∈ H.piece 3 1, L x = 0 → x ≠ 0 → (B.baseChange ℂ (conjugate _ x) x).re < 0) ∧
      (∀ x ∈ H.piece 2 2, L x = 0 → 0 ≤ (B.baseChange ℂ (conjugate _ x) x).re) := by
  let scale := (fubiniStudyTopDegreeQ W 3 hW.symm)⁻¹
  obtain ⟨hScale,hStrict⟩ := primitiveMiddleFour_normalized_pairing W hW
  let B : LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])
  let J := bettiComplexificationEquiv W 4
  obtain ⟨hSym,_⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
  have hPair (x : ℂ ⊗[ℚ] W.rationalCohomology 4) :
      (scale • B).baseChange ℂ (conjugate _ x) x = (scale : ℂ) *
        projectiveComplexPairing W 4 4 (by rw [hW]) (J x) (bettiConjugation W.presentation 4 (J x)) := by
    rw [rationalBilinearForm_baseChange_smul,
      rationalBilinearForm_baseChange_symmetric _ hSym (conjugate _ x) x,
      projectiveMiddlePairing_complexification W hW,projectiveDegreeFourBettiConjugation W x]
    rw [Algebra.smul_def]
    rfl
  have h (i : ℕ × ℕ) (hi : i.1+i.2=4) (x : ℂ ⊗[ℚ] W.rationalCohomology 4)
      (hx : x ∈ (projectiveBettiPure W 4 (by decide)).piece i.1 i.2)
      (hp : (rationalLefschetzCup W (fubiniStudyClassQ W) 4).baseChange ℂ x = 0) (hn : x ≠ 0) :
      0 < (primitiveMiddleFourPhase ⟨i,hi⟩ * (scale • B).baseChange ℂ (conjugate _ x) x).re := by
    have hx' := (projectiveBettiPure_piece (X := W) (by decide) hi x).mp hx
    have hz : J x ≠ 0 := fun he => hn (J.injective (he.trans J.map_zero.symm))
    have hp' := projectivePrimitiveFour_rightCup_eq_zero W (fubiniStudyClassQ W) x hp
    rw [hPair,← mul_assoc]
    exact hStrict ⟨i,hi⟩ (J x) hx' hz hp'
  refine ⟨hScale,?_,?_⟩
  · intro x hx hp hn
    have hh := h (3,1) rfl x hx hp hn
    rw [primitiveMiddleFourPhase_threeOne,neg_mul,one_mul,Complex.neg_re] at hh
    exact neg_pos.mp hh
  · intro x hx hp
    by_cases hn : x = 0
    · simp [hn]
    · have hh := h (2,2) rfl x hx hp hn
      rw [primitiveMiddleFourPhase_balanced,one_mul] at hh
      exact hh.le

#print axioms primitiveMiddleFourPhase_threeOne
#print axioms fubiniStudy_primitiveFourfoldBettiSigns

end
end Mumford.Betti
