import MumfordUpstream.CubicCertifiedMarkedCompactPaths
import MumfordUpstream.CyclicPeriodCanonicalDeckClass

/-! The actual compact Hodge evaluations in one marked period chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The ratios of evaluations on six fixed source classes, transported by the
same unbranched marking, cover an open subset of the certified period chart.
Their evaluations use the actual compact first Hodge class. -/
theorem exists_certified_open_ratios_from_marked_compactHodgeClasses (b : CoverType)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ)
      (W : Fin 6 → ClosedPeriodWord b (fixedBranchSlice a lambdaValue x).points)
      (U : Set (Fin 5 → ℂ)),
      Function.Injective (fixedBranchSlice a lambdaValue x).points ∧
      IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e : Fin 5 → ℂ,
        let p := (fixedBranchSlice a lambdaValue x).points
        let t := fixedBranchSlice a lambdaValue (x + e)
        ∃ hp : Function.Injective t.points,
          restriction.certifies t ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
            range (movingSectionAmbientPoint t.rows t.gamma) ∧
          ∃ (H : unbranchedCover b p ≃ₜ unbranchedCover b t.points)
            (V : Fin 6 → ClosedPeriodWord b t.points),
            (∀ ζ (hζ : ζ^b.coverDegree = 1) z,
              H (rotateCoverPoint b p ζ hζ z) = rotateCoverPoint b t.points ζ hζ (H z)) ∧
            let j := unbranchedPeriodInclusion b t.points hp
            let P := schemePointSpace (compactPeriodVariety b t.points hp).toOver
            (∀ i, (V i).singularClass (R := ℚ) j = singularHomologyPushforward (R := ℚ)
              ((TopCat.isoOfHomeo H).hom ≫ j) 1 ((W i).singularClass (R := ℚ) (𝟙 _))) ∧
            ∃ α : Basic.singularCohomology (ModuleCat.of ℚ ℂ) P 1,
              let αC := (Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ)
                (ModuleCat.of ℂ ℂ) P 1).hom α
              αC ∈ Target.projectiveBettiHodgeFiltration
                (compactPeriodSmoothProjectivePresentation b t.points hp) 1 1 ∧
              (∀ (ζ : ℂ) (hζ : ζ^b.coverDegree = 1),
                (compactPeriodBettiH1Deck b t.points hp ζ hζ).hom αC = ζ⁻¹ • αC) ∧
              let ev (i : Fin 6) := Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1 α
                ((V i).singularClass (R := ℚ) j)
              ev 0 ≠ 0 ∧ normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev i) 0 = y ∧
                ∀ i, ev i = (V i).2.integralOne := by
  obtain ⟨a,lambdaValue,x,W,U,hp₀,hOpen,hU,hImage⟩ :=
    exists_certified_open_ratios_from_marked_compactPathWords b restriction
  refine ⟨a,lambdaValue,x,W,U,hp₀,hOpen,hU,?_⟩
  intro y hy
  obtain ⟨e,hp,hCert,hJac,H,V,hDeck,hNonzero,hRatio,hV⟩ := hImage y hy
  let t := fixedBranchSlice a lambdaValue (x + e)
  let P := schemePointSpace (compactPeriodVariety b t.points hp).toOver
  let j := unbranchedPeriodInclusion b t.points hp
  obtain ⟨α,_,hHodge,hBettiDeck,hEval⟩ := exists_compactFirstInverseDeckHodgeClass b t.points hp
  let ev (i : Fin 6) := Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1 α
    ((V i).singularClass (R := ℚ) j)
  have hev (i : Fin 6) : ev i = (V i).2.integralOne := by
    dsimp only [ev,j]
    rw [← compactPeriodVarietyPathInclusion_eq_unbranchedPeriodInclusion]
    exact hEval (V i)
  refine ⟨e,hp,hCert,hJac,H,V,hDeck,hV,α,hHodge,hBettiDeck,?_,?_,hev⟩
  · change ev 0 ≠ 0
    rwa [hev]
  · change normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => ev i) 0 = y
    funext i
    simpa only [normalizedPeriodRatios,hev] using congrFun hRatio i

#print axioms exists_certified_open_ratios_from_marked_compactHodgeClasses

end

end MumfordUpstream.CubicAmbientTopology
