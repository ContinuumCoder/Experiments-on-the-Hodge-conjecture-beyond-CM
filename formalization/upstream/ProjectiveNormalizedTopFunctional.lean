import MumfordUpstream.ProjectiveTopCupDetection
import MumfordUpstream.ProjectiveTopKahlerNonzero

/-! The positive metric functional and rational Poincaré evaluation
are proportional on the top Betti cohomology of a projective variety. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerCohomologyFunctional.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Powers.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCupUnit.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ComplexPairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Form.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500
set_option maxHeartbeats 2700000

def projectiveTopEvaluation (X : Variety) (n : ℕ) (h : n = 2 * X.complexDimension) :
    X.complexCohomology n →ₗ[ℂ] ℂ :=
  (projectiveComplexPairing X n 0 h).flip
    (singularCohomologyCupUnit (R := ℂ) (TopCat.of X.analyticSpace))

theorem projectiveTopEvaluation_injective (X : Variety) (n : ℕ)
    (h : n = 2 * X.complexDimension) : Function.Injective (projectiveTopEvaluation X n h) := by
  let _ := integralProjective_analyticPathConnected X
  apply (LinearMap.ker_eq_bot).mp
  exact eq_bot_iff.mpr (fun z hz => by
    apply (Submodule.mem_bot ℂ).mpr
    have hcup := (top_cup_eq_zero_iff_projectiveComplexPairing X n 0 h z
      (singularCohomologyCupUnit (R := ℂ) (TopCat.of X.analyticSpace))).mpr hz
    rw [cohomologyCup_cupUnit] at hcup
    exact hcup)

theorem projectiveTopEvaluation_cup (X : Variety) (p q : ℕ)
    (h : p + q = 2 * X.complexDimension) (a : X.complexCohomology p) (b : X.complexCohomology q) :
    projectiveTopEvaluation X (p+q) h (singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) p q a b) =
      projectiveComplexPairing X p q h a b := by
  let T := TopCat.of X.analyticSpace
  let z := singularCohomologyCup (R := ℂ) T p q a b
  let orientation := rationalFundamental X (p+q) h
  change evaluateComplexOnRationalHomology T (p+q)
      (singularCohomologyCup (R := ℂ) T (p+q) 0 z (singularCohomologyCupUnit (R := ℂ) T)) orientation =
    evaluateComplexOnRationalHomology T (p+q) z orientation
  have hunit : singularCohomologyCup (R := ℂ) T (p+q) 0 z
      (singularCohomologyCupUnit (R := ℂ) T) = z :=
    cohomologyCup_cupUnit (R := ℂ) (TopCat.toSSet.obj T) z
  exact congrArg (fun u => evaluateComplexOnRationalHomology T (p+q) u orientation) hunit

/-- The rational evaluation of the actual top Fubini--Study power. -/
def fubiniStudyTopDegreeQ (X : Variety) (k : ℕ) (hX : k+1 = X.complexDimension) : ℚ :=
  rationalCupPairing (TopCat.of X.analyticSpace) ((k+1)+(k+1)) 0
    (rationalFundamental X ((k+1)+(k+1)) (by omega)) (fubiniStudyPowerQ X (k+1))
    (singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace))

theorem fubiniStudyTopFunctional_eq_positive_normalized (X : Variety) (k : ℕ)
    (hX : k+1 = X.complexDimension) :
    let d := fubiniStudyTopDegreeQ X k hX
    d ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : X.complexCohomology ((k+1)+(k+1)),
      fubiniStudyBettiFunctional X k z = (c : ℂ) * ((d⁻¹ : ℚ) : ℂ) *
        projectiveTopEvaluation X ((k+1)+(k+1)) (by omega) z := by
  let _ : MeasurableSpace X.analyticSpace := borel _
  let _ : BorelSpace X.analyticSpace := ⟨rfl⟩
  let n := (k+1)+(k+1)
  have hn : n = 2*X.complexDimension := by dsimp [n]; omega
  let e := projectiveTopEvaluation X n hn
  let L := fubiniStudyBettiFunctional X k
  let Ω := fubiniStudyPower X (k+1)
  let q := fubiniStudyPowerQ X (k+1)
  let w := X.rationalCohomologyInclusion n q
  have hq : q ≠ 0 := fubiniStudyPowerQ_top_ne_zero X k hX
  have hw : w ≠ 0 := fun h => hq (X.rationalCohomologyInclusion_injective n (h.trans (map_zero _).symm))
  have hE := projectiveTopEvaluation_injective X n hn
  have hEw : e w ≠ 0 := fun h => hw (hE (h.trans (map_zero e).symm))
  let uq := singularCohomologyCupUnit (R := ℚ) (TopCat.of X.analyticSpace)
  let d := fubiniStudyTopDegreeQ X k hX
  have hR : e w = (d : ℂ) := by
    have hunit : X.rationalCohomologyInclusion 0 uq =
        singularCohomologyCupUnit (R := ℂ) (TopCat.of X.analyticSpace) :=
      rationalToComplexCohomology_unit (TopCat.of X.analyticSpace)
    have he : projectiveComplexPairing X n 0 hn w (X.rationalCohomologyInclusion 0 uq) = (d : ℂ) :=
      complexCupPairing_rational _ n 0 (rationalFundamental X n hn) q uq
    exact (congrArg (projectiveComplexPairing X n 0 hn w) hunit).symm.trans he
  have hd : d ≠ 0 := fun hz => hEw (by rw [hR, hz, Rat.cast_zero])
  have hwForm : (X.deRhamBettiIso n).hom (X.deRhamClass n Ω) = w := fubiniStudyPower_comparison X (k+1)
  have hL : L w = projectiveL2Pair X n Ω.val Ω.val := by
    change fubiniStudyBettiFunctional X k w = _
    rw [← hwForm, fubiniStudyBettiFunctional_formClass]
  have hΩ : Ω.val ≠ 0 := by
    intro hz
    have he : Ω = 0 := Subtype.ext hz
    apply hw
    rw [← hwForm, he, map_zero, map_zero]
  let c := (L w).re
  have hc : 0 < c := by
    change 0 < (L w).re
    rw [hL]
    by_contra h
    exact hΩ (projectiveL2Pair_self_re_nonpos X n Ω.val (le_of_not_gt h))
  have hReal : (c : ℂ) = L w := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, hL]
      have h := congrArg Complex.im (projectiveL2Pair_symm X n Ω.val Ω.val)
      rw [Complex.star_def, Complex.conj_im] at h
      linarith
  refine ⟨hd, c, hc, ?_⟩
  intro z
  let t := e z / e w
  have hZ : t • w = z := by
    apply hE
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ (e z) hEw
  change L z = (c : ℂ) * ((d⁻¹ : ℚ) : ℂ) * e z
  calc
    L z = L (t • w) := congrArg L hZ.symm
    _ = t * L w := by rw [map_smul, smul_eq_mul]
    _ = _ := by
      change (e z / e w) * L w = _
      rw [← hReal, hR, Rat.cast_inv, div_eq_mul_inv]
      ring

theorem exists_fubiniStudyTopFunctional_rational_normalization (X : Variety) (k : ℕ)
    (hX : k+1 = X.complexDimension) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : X.complexCohomology ((k+1)+(k+1)),
      fubiniStudyBettiFunctional X k z = (c : ℂ) * ((d⁻¹ : ℚ) : ℂ) *
        projectiveTopEvaluation X ((k+1)+(k+1)) (by omega) z :=
  ⟨fubiniStudyTopDegreeQ X k hX, fubiniStudyTopFunctional_eq_positive_normalized X k hX⟩

#print axioms projectiveTopEvaluation_injective
#print axioms projectiveTopEvaluation_cup
#print axioms fubiniStudyTopFunctional_eq_positive_normalized
#print axioms exists_fubiniStudyTopFunctional_rational_normalization

end
end Mumford.Betti
