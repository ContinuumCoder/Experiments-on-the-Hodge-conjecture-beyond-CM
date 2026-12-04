import MumfordUpstream.LocalRelativePathCocycle
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup

/-! A normalized crossing class identifies the coefficient of a local
cap from its evaluation on a single transverse path. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup.Constructions
open OAI.AlgebraicTopology.Duality.Poincare

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev Q := ModuleCat.of ℚ ℚ

/-- If the complement of the first wall has the two specified sides,
its jump multiplies the normalized wall pairing to give the evaluation
on the actual cap class. -/
theorem relativeWallCap_evaluation_eq_crossing_coefficient
    (X : TopCat) [ContractibleSpace X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (t : TopCat.I ⟶ X)
    (hparts : ∀ x : A, ∃ p : TopCat.I ⟶ TopCat.of A,
      p 0 = x ∧ ((p 1).val = t 0 ∨ (p 1).val = t 1))
    (a a₀ : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1)
    (hunit : relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) = 1)
    (b : relativeSingularCohomology Q X B 1)
    (z : relativeSingularHomology X (A ∪ B) 2) :
    relativeHomologyEvaluation Q X B 1 b
      (SupportRelativeCapHomology.twoSupportRelativeCapHomology X A B hA hB 1 1
        (Representatives.cochainClass _ 1 a) z) =
    relativeDegreewiseChainDualEquiv Q X A 1 a.val
        ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) *
      RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B) 2
        (twoSupportCohomologyCup X A B hA hB 1 1 (Representatives.cochainClass _ 1 a₀) b) z := by
  let r := relativeDegreewiseChainDualEquiv Q X A 1 a.val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t))
  have hScale : Representatives.cochainClass _ 1 a = r • Representatives.cochainClass _ 1 a₀ :=
    relativeWallClass_eq_smul_of_crossing_evaluation X A t hparts a a₀ hunit
  rw [← twoSupportCohomologyCup_evaluation X A B hA hB 1 1,
    hScale, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The clipped difference contributes a negative oriented edge.
With the reversed wall order the normalization is also negative, so
the resulting upward jump is the inverse of the positive cup value. -/
theorem relativeWallCap_crossingCoefficient_of_clipped_difference
    (X : TopCat) [ContractibleSpace X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (t : TopCat.I ⟶ X)
    (hparts : ∀ x : A, ∃ p : TopCat.I ⟶ TopCat.of A,
      p 0 = x ∧ ((p 1).val = t 0 ∨ (p 1).val = t 1))
    (a a₀ : Representatives.cochainCocycles (relativeSingularCochains Q X A) 1)
    (hunit : relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) = 1)
    (b : relativeSingularCohomology Q X B 1)
    (z : relativeSingularHomology X (A ∪ B) 2) (scale : ℚ) (hScaleNe : scale ≠ 0)
    (hNorm : RelativeUniversalCoefficient.relativeRationalHomologyEvaluation X (A ∪ B) 2
      (twoSupportCohomologyCup X A B hA hB 1 1 (Representatives.cochainClass _ 1 a₀) b) z = -scale)
    (hClip : relativeHomologyEvaluation Q X B 1 b
      (SupportRelativeCapHomology.twoSupportRelativeCapHomology X A B hA hB 1 1
        (Representatives.cochainClass _ 1 a) z) = -1) :
    relativeDegreewiseChainDualEquiv Q X A 1 a.val
      ((relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) t)) = scale⁻¹ := by
  have h := relativeWallCap_evaluation_eq_crossing_coefficient
    X A B hA hB t hparts a a₀ hunit b z
  rw [hNorm,hClip,mul_neg,neg_inj] at h
  rw [← one_div]
  exact (eq_div_iff hScaleNe).mpr h.symm

#print axioms relativeWallCap_evaluation_eq_crossing_coefficient
#print axioms relativeWallCap_crossingCoefficient_of_clipped_difference

end

end MumfordUpstream
