import MumfordUpstream.CyclicPeriodAnalyticDeckCocycle
import MumfordUpstream.CyclicPeriodBettiRestrictionInjectivity

/-! The inverse deck character and the rational period pairings of the same
compact Betti class. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The first compact Hodge class has the inverse deck character and evaluates
on the original rational closed words by the actual periods. -/
theorem exists_compactFirstInverseDeckHodgeClass :
    let P := schemePointSpace (compactPeriodVariety b p hp).toOver
    ∃ α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) P 1,
      let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
        (ModuleCat.of ℂ ℂ) P 1).hom α
      α ≠ 0 ∧
      αC ∈ Target.projectiveBettiHodgeFiltration
        (compactPeriodSmoothProjectivePresentation b p hp) 1 1 ∧
      (∀ (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1),
        (compactPeriodBettiH1Deck b p hp ζ hζ).hom αC = ζ⁻¹ • αC) ∧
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
  let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
    (ModuleCat.of ℂ ℂ) P 1).hom α
  have hαC : αC = Representatives.singularClass (ModuleCat.of ℂ ℂ) P 1 c :=
    singularCocycle_restrictRationalScalars_class P 1 c
  refine ⟨α, ?_, ?_, ?_, hEv⟩
  · intro hZero
    obtain ⟨W, hW⟩ := exists_nonzeroClosedWordPeriod b p hp
    apply hW
    simpa only [hZero, map_zero, LinearMap.zero_apply] using (hEv W).symm
  · change αC ∈ _
    rw [hαC]
    exact hc
  · intro ζ hζ
    change (compactPeriodBettiH1Deck b p hp ζ hζ).hom αC = ζ⁻¹ • αC
    rw [hαC]
    apply compactPeriodBettiH1RestrictAnalytic_injective b p hp
    rw [map_smul]
    exact compactFirstCocycle_deck_restricts b p hp c hcp ζ hζ

#print axioms exists_compactFirstInverseDeckHodgeClass

end

end MumfordUpstream.CyclicPeriodCompactCurve
