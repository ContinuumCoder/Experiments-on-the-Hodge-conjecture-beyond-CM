import MumfordUpstream.CyclicPeriodStraightFormCoefficient
import MumfordUpstream.CyclicPeriodStraightInterval
import MumfordUpstream.CyclicPeriodCocycleRationalScalars

/-! The first compact Hodge class has the original, undivided path periods. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The open coordinates as points of the native smooth projective model. -/
def compactPeriodVarietyPathInclusion :
    TopCat.of (unbranchedCover b p) ⟶ schemePointSpace (compactPeriodVariety b p hp).toOver :=
  compactPeriodPathInclusion b p hp

private theorem integralOne_eq_transportedConstant {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) :
    W.integralOne = W.transportedPeriod (fun (_ : ℂ) _ => 1) 0 := by
  induction W with
  | nil => rfl
  | segment P =>
      simp only [CoverPeriodWord.integralOne, CoverPeriodWord.transportedPeriod,
        CoverIntervalPath.wordSegmentPeriod, CoverIntervalPath.integral, one_mul, one_div]
  | append P Q hP hQ => exact congrArg₂ (· + ·) hP hQ
  | reverse P hP => exact congrArg Neg.neg hP

include hp in
/-- Some actual closed word has a nonzero period of the first form. -/
theorem exists_nonzeroClosedWordPeriod :
    ∃ W : ClosedPeriodWord b p, W.2.integralOne ≠ 0 := by
  obtain ⟨W, _, hW⟩ := exists_indexed_closedPeriodWords_with_nonzero_first b p hp
  refine ⟨W 0, ?_⟩
  rw [integralOne_eq_transportedConstant b p (W 0).2,
    (W 0).2.transportedPeriod_central (fun (_ : ℂ) _ => 1) 0 (W 0).2.baseSupport
      (fun _ h => h) (fun _ _ => rfl)]
  exact neg_ne_zero.mpr hW

/-- The ordinary Betti representative of the first form has the actual
local primitive differences on both compact normalized covers. -/
theorem exists_compactFirstHodgeCocycle :
    ∃ c : Representatives.singularCocycles (ModuleCat.of ℂ ℂ)
        (schemePointSpace (compactPeriodVariety b p hp).toOver) 1,
      Representatives.singularClass (ModuleCat.of ℂ ℂ) _ 1 c ∈
        Target.projectiveBettiHodgeFiltration
          (compactPeriodSmoothProjectivePresentation b p hp) 1 1 ∧
      RestrictsToPeriodPrimitives (compactPeriodVarietyPathInclusion b p hp) c (fun _ => 1) := by
  let V := compactPeriodVariety b p hp
  obtain ⟨η, hηtype, hηlocal⟩ := exists_closedPure_firstPeriodForm b p hp
  have hmem := compactPeriod_pureOne_deRhamBetti_mem_F1 b p hp η hηtype
  obtain ⟨c, hc, hcLocal⟩ := exists_projectiveBettiCocycle_restrictingToPeriodPrimitives
    V η (compactPeriodVarietyPathInclusion b p hp) (fun _ => 1) (by
      intro D x y
      refine ⟨compactPeriodStraightSmoothSimplex b p hp D x y,
        compactPeriodStraightSmoothSimplex_forget b p hp D x y, ?_⟩
      intro G hG
      refine compactPeriodStraightSimplex_integration_eq_sub
        b p D x y hp η.val (fun _ => 1) G continuousOn_const hG ?_
      intro t ht
      simpa only [div_eq_mul_inv, one_mul] using
        compactPeriodStraightForm_coefficient b p hp η.val (hηlocal false) D x y t ht)
  refine ⟨c, ?_, hcLocal⟩
  rw [hc]
  exact hmem

/-- Each actual period is evaluation of one class in the native compact
first Hodge filtration on its original closed-word cycle. -/
theorem exists_compactFirstHodgeClass_closedWordPeriods :
    ∃ α : (compactPeriodVariety b p hp).complexCohomology 1,
      α ∈ Target.projectiveBettiHodgeFiltration
        (compactPeriodSmoothProjectivePresentation b p hp) 1 1 ∧
      ∀ W : ClosedPeriodWord b p,
        Evaluation.singularEvaluation (ModuleCat.of ℂ ℂ)
          (schemePointSpace (compactPeriodVariety b p hp).toOver) 1 α
          (W.singularClass (compactPeriodVarietyPathInclusion b p hp)) = W.2.integralOne := by
  obtain ⟨c, hc, hcp⟩ := exists_compactFirstHodgeCocycle b p hp
  exact ⟨Representatives.singularClass (ModuleCat.of ℂ ℂ) _ 1 c, hc,
    fun W => W.singularEvaluation_eq_integralOne _ c hcp⟩

/-- The same first Hodge class evaluates to the original periods on
the rational cycles used for the compact period marking. -/
theorem exists_compactFirstHodgeClass_rationalClosedWordPeriods :
    let P := schemePointSpace (compactPeriodVariety b p hp).toOver
    ∃ α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) P 1,
      α ≠ 0 ∧ (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
          (ModuleCat.of ℂ ℂ) P 1).hom α ∈
        Target.projectiveBettiHodgeFiltration
          (compactPeriodSmoothProjectivePresentation b p hp) 1 1 ∧
      ∀ W : ClosedPeriodWord b p,
        Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1 α
          (W.singularClass (compactPeriodVarietyPathInclusion b p hp)) = W.2.integralOne := by
  let P := schemePointSpace (compactPeriodVariety b p hp).toOver
  obtain ⟨c, hc, hcp⟩ := exists_compactFirstHodgeCocycle b p hp
  let cQ := singularCocycle_restrictRationalScalars P 1 c
  let α := Representatives.singularClass (ModuleCat.of ℚ ℂ) P 1 cQ
  have hEv (W : ClosedPeriodWord b p) :
      Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1 α
        (W.singularClass (compactPeriodVarietyPathInclusion b p hp)) = W.2.integralOne :=
    W.singularEvaluation_eq_integralOne _ cQ (hcp.restrictRationalScalars _ c _)
  refine ⟨α, ?_, ?_, hEv⟩
  · intro hZero
    obtain ⟨W, hW⟩ := exists_nonzeroClosedWordPeriod b p hp
    apply hW
    simpa only [hZero, map_zero, LinearMap.zero_apply] using (hEv W).symm
  · change (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
        (ModuleCat.of ℂ ℂ) P 1).hom (Representatives.singularClass (ModuleCat.of ℚ ℂ) P 1 cQ) ∈ _
    rw [singularCocycle_restrictRationalScalars_class]
    exact hc

#print axioms exists_compactFirstHodgeCocycle
#print axioms exists_compactFirstHodgeClass_closedWordPeriods
#print axioms exists_compactFirstHodgeClass_rationalClosedWordPeriods

end

end MumfordUpstream.CyclicPeriodCompactCurve
