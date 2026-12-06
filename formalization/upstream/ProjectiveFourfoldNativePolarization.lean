import MumfordUpstream.ProjectiveTateLefschetzPolarization
import MumfordUpstream.ProjectivePrimitiveFourBetti
import MumfordUpstream.PrimitiveMiddleFourStrictPairing
import MumfordUpstream.RationalConnectedDegreeTwo
import MumfordUpstream.GaussianAuxiliarySmoothProjective

/-! The native Fubini–Study form realizes the polarization and
off-diagonal pairing needed on a rationally connected fourfold. -/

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
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500

theorem rationallyConnectedFourfoldMiddlePolarization : RationallyConnectedFourfoldMiddlePolarization := by
  classical
  intro W hW hRC
  let E := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliaryVariety .E₀
  have hE : E.complexDimension = 1 := MumfordUpstream.GaussianAuxiliaryCurves.compactAuxiliary_complexDimension .E₀
  have hT := rationallyConnected_fourfold_hodgeClasses_one_eq_top E hE W hW hRC
  obtain ⟨scale,_,hStrict⟩ := exists_primitiveMiddleFour_normalized_pairing W hW
  let phase (i : ℕ × ℕ) : ℂ :=
    if h : i.1+i.2 = 4 then primitiveMiddleFourPhase ⟨i,h⟩ else 1
  have hPhase : phase (2,2) = 1 := by
    simpa only [phase,dite_eq_left (show (2 : ℕ)+2=4 from rfl)] using primitiveMiddleFourPhase_balanced
  apply projectiveTateLefschetzPolarization_of_primitive W hW hT (fubiniStudyClassQ W)
    (projectiveFubiniStudy_rationalLefschetzSquare W hW) scale phase hPhase
  intro i x hx hP hne
  by_cases hi : i.1+i.2 = 4
  · let J := bettiComplexificationEquiv W 4
    have hx' := (projectiveBettiPure_piece (X := W) (by decide) hi x).mp hx
    have hz : J x ≠ 0 := fun h => hne (J.injective (h.trans J.map_zero.symm))
    have hp := projectivePrimitiveFour_rightCup_eq_zero W (fubiniStudyClassQ W) x hP
    have h := hStrict ⟨i,hi⟩ (J x) hx' hz hp
    obtain ⟨hSym,_⟩ := projectiveMiddlePairing_symmetric_nondegenerate W hW
    rw [rationalBilinearForm_baseChange_symmetric _ hSym (conjugate _ x) x,
      projectiveMiddlePairing_complexification W hW,projectiveDegreeFourBettiConjugation W x]
    simp only [phase,dite_eq_left hi]
    let z := projectiveComplexPairing W 4 4 (by rw [hW]) (J x) (bettiConjugation W.presentation 4 (J x))
    let phase₀ := primitiveMiddleFourPhase ⟨i,hi⟩
    change 0 < (phase₀ * (scale • z)).re
    change 0 < (phase₀ * (scale : ℂ) * z).re at h
    have he : phase₀ * (scale • z) = phase₀ * (scale : ℂ) * z := by
      rw [Algebra.smul_def,mul_assoc] <;> rfl
    exact he.symm ▸ h
  · rw [(projectiveBettiPure W 4 (by decide)).piece_eq_bot_of_add_ne i.1 i.2 hi,Submodule.mem_bot] at hx
    exact (hne hx).elim

#print axioms rationallyConnectedFourfoldMiddlePolarization

end
end Mumford.Betti
