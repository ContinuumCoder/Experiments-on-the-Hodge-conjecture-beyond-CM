import MumfordUpstream.CubicCertifiedCompactPaths
import MumfordUpstream.CyclicPeriodCanonicalDeckClass

/-! The certified open ratios are evaluations in the actual compact Hodge filtration. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

/-- The six closed-word ratios are realized by actual compact Hodge classes
and rational singular cycles on the certified parameter slice. -/
theorem exists_certified_open_ratios_from_compactHodgeClasses (b : CoverType) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) (U : Set (Fin 5 → ℂ)),
      IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e : Fin 5 → ℂ,
        let t := fixedBranchSlice a lambdaValue (x + e)
        ∃ hp : Function.Injective t.points,
          t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
            range (movingSectionAmbientPoint t.rows t.gamma) ∧
          let V := compactPeriodVariety b t.points hp
          let P := schemePointSpace V.toOver
          ∃ α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) P 1,
            let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
              (ModuleCat.of ℂ ℂ) P 1).hom α
            αC ∈
              Target.projectiveBettiHodgeFiltration
                (compactPeriodSmoothProjectivePresentation b t.points hp) 1 1 ∧
            (∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1),
              (compactPeriodBettiH1Deck b t.points hp ζ hζ).hom αC = ζ⁻¹ • αC) ∧
            ∃ W : Fin 6 → ClosedPeriodWord b t.points,
              let ev (i : Fin 6) :=
                Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1 α
                  ((W i).singularClass (compactPeriodVarietyPathInclusion b t.points hp))
              ev 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev i) 0 = y := by
  obtain ⟨a, lambdaValue, x, U, ho, hn, h⟩ :=
    exists_certified_open_ratios_from_compactPathWords b
  refine ⟨a, lambdaValue, x, U, ho, hn, ?_⟩
  intro y hy
  obtain ⟨e, hp, hC, hJ, W, h0, hW⟩ := h y hy
  let t := fixedBranchSlice a lambdaValue (x + e)
  obtain ⟨α, _, hα, hDeck, he⟩ := exists_compactFirstInverseDeckHodgeClass b t.points hp
  refine ⟨e, hp, hC, hJ, α, hα, hDeck, W, ?_, ?_⟩
  · exact fun hZero => h0 ((he (W 0)).symm.trans hZero)
  · have hEq : (fun (_ : Fin 5 → ℂ) i =>
        Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ)
          (schemePointSpace (compactPeriodVariety b t.points hp).toOver) 1 α
          ((W i).singularClass (compactPeriodVarietyPathInclusion b t.points hp))) =
        (fun (_ : Fin 5 → ℂ) i => (W i).2.integralOne) :=
        funext (fun _ => funext (fun i => he (W i)))
    rw [hEq]
    exact hW

#print axioms exists_certified_open_ratios_from_compactHodgeClasses

end

end MumfordUpstream.CubicAmbientTopology
