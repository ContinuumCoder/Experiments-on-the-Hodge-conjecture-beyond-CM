import MumfordUpstream.ProjectiveTateLefschetzCup
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing
import OAI.AlgebraicTopology.Products.CupGradedCommutativity

/-! Identification of the primitive Hodge–Riemann test with the
rational middle pairing after complexification. -/

namespace Mumford.Betti

open CategoryTheory
open MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupGradedCommutativity
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200

private abbrev B (W : Variety) (hW : W.complexDimension = 4) :
    LinearMap.BilinForm ℚ (W.rationalCohomology 4) := pairingLinear W 4 4 (by rw [hW])
private abbrev E (W : Variety) := bettiComplexificationEquiv W 4

theorem projectiveMiddlePairing_complexification (W : Variety) (hW : W.complexDimension = 4)
    (x y : ℂ ⊗[ℚ] W.rationalCohomology 4) :
    (B W hW).baseChange ℂ x y =
      projectiveComplexPairing W 4 4 (by rw [hW]) (E W x) (E W y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      rw [LinearMap.BilinForm.baseChange_tmul]
      change pairing W 4 4 _ x y • (a*b) =
        projectiveComplexPairing W 4 4 _ (singularCohomologyComplexification _ 4 (a ⊗ₜ[ℚ] x))
          (singularCohomologyComplexification _ 4 (b ⊗ₜ[ℚ] y))
      simp only [singularCohomologyComplexification_tmul,map_smul,LinearMap.smul_apply,smul_smul,
        mul_comm b a]
      change _ = (a*b) • projectiveComplexPairing W 4 4 _
        (W.rationalCohomologyInclusion 4 x) (W.rationalCohomologyInclusion 4 y)
      rw [projectiveComplexPairing_rational_cap]
      have h := evaluateComplexOnRationalHomology_smul_rational
        (TopCat.of W.analyticSpace) 4 (1 : ℂ) y ((W.poincareDuality 4 4 (by rw [hW])).hom x)
      rw [one_smul] at h
      change evaluateComplexOnRationalHomology (TopCat.of W.analyticSpace) 4
        (W.rationalCohomologyInclusion 4 y) _ = pairing W 4 4 _ x y • (1 : ℂ) at h
      rw [h,← smul_comm,smul_eq_mul,mul_one]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]

theorem projectiveDegreeFourBettiConjugation (W : Variety) (x : ℂ ⊗[ℚ] W.rationalCohomology 4) :
    E W (conjugate (W.rationalCohomology 4) x) = bettiConjugation W.presentation 4 (E W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    change singularCohomologyComplexification _ 4 (conjugate _ (z ⊗ₜ[ℚ] x)) =
      bettiConjugation W.presentation 4 (singularCohomologyComplexification _ 4 (z ⊗ₜ[ℚ] x))
    rw [conjugate_tmul,singularCohomologyComplexification_tmul,
      singularCohomologyComplexification_tmul,map_smulₛₗ]
    exact congrArg (fun v : W.presentation.complexCohomology 4 => Complex.conjAe z • v)
      (projectiveBettiConjugation_rational_positive W.presentation 3 x).symm
  | add a b ha hb => simp only [map_add,ha,hb]

theorem projectivePrimitiveFour_rightCup_eq_zero (W : Variety) (c : W.rationalCohomology 2)
    (x : ℂ ⊗[ℚ] W.rationalCohomology 4)
    (hPrim : (rationalLefschetzCup W c 4).baseChange ℂ x = 0) :
    singularCohomologyCup (R := ℂ) (TopCat.of W.analyticSpace) 4 2
      (E W x) (W.rationalCohomologyInclusion 2 c) = 0 := by
  have hl := (rationalLefschetzCup_complexification W c 4 x).symm
  rw [hPrim,map_zero] at hl
  have hLC : singularCohomologyCup (R := ℂ) (TopCat.of W.analyticSpace) 2 4
      (W.rationalCohomologyInclusion 2 c) (E W x) = 0 := hl
  have he := singularCohomologyCup_graded_comm (TopCat.of W.analyticSpace)
    (p := 4) (q := 2) (E W x) (W.rationalCohomologyInclusion 2 c)
  rw [hLC] at he
  simpa using he

theorem projectivePrimitiveFour_middlePairing_ne_zero (W : Variety) (hW : W.complexDimension = 4)
    (c : W.rationalCohomology 2)
    (hR : ∀ (i : Bidegree 4) (z : W.complexCohomology 4), z ∈ hodgePiece W.presentation 4 i →
      singularCohomologyCup (R := ℂ) (TopCat.of W.analyticSpace) 4 2 z
        (W.rationalCohomologyInclusion 2 c) = 0 →
      projectiveComplexPairing W 4 4 (by rw [hW]) z (bettiConjugation W.presentation 4 z) = 0 → z = 0)
    (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] W.rationalCohomology 4}
    (hx : x ∈ (projectiveBettiPure W 4 (by decide)).piece i.1 i.2)
    (hPrim : (rationalLefschetzCup W c 4).baseChange ℂ x = 0) (hne : x ≠ 0) :
    (B W hW).baseChange ℂ x (conjugate (W.rationalCohomology 4) x) ≠ 0 := by
  intro hPair
  by_cases hi : i.1+i.2 = 4
  · have hat := (projectiveBettiPure_piece (X := W) (by decide) hi x).mp hx
    rw [projectiveMiddlePairing_complexification,projectiveDegreeFourBettiConjugation] at hPair
    have hz := hR ⟨i,hi⟩ (E W x) hat (projectivePrimitiveFour_rightCup_eq_zero W c x hPrim) hPair
    exact hne ((E W).injective (hz.trans ((E W).map_zero).symm))
  · rw [(projectiveBettiPure W 4 (by decide)).piece_eq_bot_of_add_ne i.1 i.2 hi,Submodule.mem_bot] at hx
    exact hne hx

#print axioms projectiveMiddlePairing_complexification
#print axioms projectiveDegreeFourBettiConjugation
#print axioms projectivePrimitiveFour_middlePairing_ne_zero

end
end Mumford.Betti
