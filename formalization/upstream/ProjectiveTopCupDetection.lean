import MumfordUpstream.BettiProductTrace
import MumfordUpstream.ProjectiveGysinComplexAdjunction
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCupUnit

/-! Recognition of a top degree Betti cup product from integration. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCupUnit.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ComplexPairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open OAI.AlgebraicTopology.Cohomology.Singular.Basic
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2100
set_option maxHeartbeats 2400000

private theorem complexDegreeZero_eq_smul_unit (X : Variety) [PathConnectedSpace X.analyticSpace]
    (a : X.complexCohomology 0) :
    ∃ z : ℂ, a = z • singularCohomologyCupUnit (R := ℂ) (TopCat.of X.analyticSpace) := by
  let T := TopCat.of X.analyticSpace
  let e := bettiComplexificationEquiv X 0
  obtain ⟨t, rfl⟩ := e.surjective a
  induction t using TensorProduct.inductionOn with
  | tmul z u =>
    by_cases hu : u = 0
    · exact ⟨0, by rw [hu, TensorProduct.tmul_zero, map_zero, zero_smul]⟩
    obtain ⟨c, hc⟩ := degreeZero_eq_smul_unit X 0 u hu u
    have hincl : e (z ⊗ₜ[ℚ] u) = z • X.rationalCohomologyInclusion 0 u := by
      change singularCohomologyComplexification _ 0 (z ⊗ₜ[ℚ] u) = _
      rw [singularCohomologyComplexification_tmul]
      rfl
    refine ⟨z * (c : ℂ), ?_⟩
    rw [hincl, hc, map_smul]
    have hunit : X.rationalCohomologyInclusion 0
        (singularCohomologyCupUnit (R := ℚ) T) =
          singularCohomologyCupUnit (R := ℂ) T := rationalToComplexCohomology_unit T
    rw [hunit]
    rw [← Rat.cast_smul_eq_qsmul ℂ, smul_smul]
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩

/-- A top-degree cup product on a connected smooth projective variety
is zero if and only if its complex Poincaré pairing vanishes. -/
theorem top_cup_eq_zero_iff_projectiveComplexPairing (X : Variety)
    [PathConnectedSpace X.analyticSpace] (p q : ℕ) (hX : p + q = 2 * X.complexDimension)
    (a : X.complexCohomology p) (b : X.complexCohomology q) :
    singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) p q a b = 0 ↔
      projectiveComplexPairing X p q hX a b = 0 := by
  let T := TopCat.of X.analyticSpace
  let z := singularCohomologyCup (R := ℂ) T p q a b
  constructor
  · intro hz
    change _ = 0 at hz
    change evaluateComplexOnRationalHomology T (p + q) z
      (OAI.AlgebraicTopology.Duality.Poincare.IntegralHomologyCoefficients.integralToScalarSingularHomology
        (R := ℚ) T (p + q) (projectiveFundamentalInDegree X p q hX)) = 0
    rw [show z = 0 from hz]
    simp [evaluateComplexOnRationalHomology]
  · intro hab
    apply projectiveComplexPairing_left_nondegenerate X (p + q) 0 hX
    intro u
    obtain ⟨c, rfl⟩ := complexDegreeZero_eq_smul_unit X u
    rw [map_smul]
    suffices hun : projectiveComplexPairing X (p + q) 0 hX z
        (singularCohomologyCupUnit (R := ℂ) T) = 0 by rw [hun, smul_zero]
    let f := OAI.AlgebraicTopology.Duality.Poincare.IntegralHomologyCoefficients.integralToScalarSingularHomology
      (R := ℚ) T (p + q) (projectiveFundamentalInDegree X p q hX)
    change evaluateComplexOnRationalHomology T (p + q)
      (singularCohomologyCup (R := ℂ) T (p + q) 0 z (singularCohomologyCupUnit (R := ℂ) T)) f = 0
    have hcup : singularCohomologyCup (R := ℂ) T (p + q) 0 z
        (singularCohomologyCupUnit (R := ℂ) T) = z :=
      cohomologyCup_cupUnit (R := ℂ) (TopCat.toSSet.obj T) z
    rw [hcup]
    exact hab

#print axioms complexDegreeZero_eq_smul_unit
#print axioms top_cup_eq_zero_iff_projectiveComplexPairing

end
end Mumford.Betti
