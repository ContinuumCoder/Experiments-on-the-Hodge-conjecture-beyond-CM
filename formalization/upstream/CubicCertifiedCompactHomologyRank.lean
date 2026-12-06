import Mumford.CyclicPeriodRatioAvoidance
import MumfordUpstream.CubicCertifiedCompactPaths
import MumfordUpstream.CyclicPeriodHomologyCharacter

/-! Six independent primitive period cycles on a certified compact family member. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- At a certified branch configuration the six native compact period cycles,
projected to the inverse deck character, are linearly independent over any
prescribed countable coefficient subfield containing the chosen deck scalar. -/
theorem exists_certified_independent_compactHomologyCycles (b : CoverType)
    (K : Subfield ℂ) [Countable K] (z : K) (hz : (z : ℂ)^b.coverDegree = 1) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ) (e : Fin 5 → ℂ),
      let t := fixedBranchSlice a lambdaValue (x + e)
      ∃ hp : Function.Injective t.points,
        t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
          range (movingSectionAmbientPoint t.rows t.gamma) ∧
        ∃ W : Fin 6 → ClosedPeriodWord b t.points,
          let j := unbranchedPeriodInclusion b t.points hp
          let v (i : Fin 6) :=
            compactPeriodInverseHomologyProjection K b t.points hp z hz
              ((1 : K) ⊗ₜ[ℚ] (W i).singularClass j)
          LinearIndependent K v ∧ ∀ i,
            compactPeriodHomologyDeck K b t.points hp z hz (v i) = z⁻¹ • v i := by
  obtain ⟨a, lambdaValue, x, U, ho, hn, hU⟩ :=
    exists_certified_open_ratios_from_compactPathWords b
  obtain ⟨y, hyU, hy⟩ := exists_open_periodRatios_avoid_coefficients K.subtype ho hn
  obtain ⟨e, hp, hC, hJ, W, h0, hW⟩ := hU y hyU
  let t := fixedBranchSlice a lambdaValue (x + e)
  let j := unbranchedPeriodInclusion b t.points hp
  let P := schemePointSpace (compactPeriodOver b t.points hp)
  let Q := ModuleCat.of ℚ ℂ
  obtain ⟨c, _, hc⟩ := exists_compactFirstHodgeCocycle b t.points hp
  let cQ : Representatives.singularCocycles Q P 1 := singularCocycle_restrictRationalScalars _ 1 c
  have hcQ : RestrictsToPeriodPrimitives j cQ (fun _ => 1) := by
    change RestrictsToPeriodPrimitives (unbranchedPeriodInclusion b t.points hp) cQ (fun _ => 1)
    rw [← compactPeriodVarietyPathInclusion_eq_unbranchedPeriodInclusion]
    exact hc.restrictRationalScalars _ _ _
  let v (i : Fin 6) :=
    compactPeriodInverseHomologyProjection K b t.points hp z hz
      ((1 : K) ⊗ₜ[ℚ] (W i).singularClass j)
  let E := extendedPeriodFunctional K
    (Evaluation.singularEvaluation Q P 1 (Representatives.singularClass Q P 1 cQ))
  have hEval (i : Fin 6) : E (v i) = (W i).2.integralOne :=
    compactPeriodInverseHomologyProjection_evaluation K b t.points hp z hz cQ hcQ (W i)
  refine ⟨a, lambdaValue, x, e, hp, hC, hJ, W, ?_, ?_⟩
  · change LinearIndependent K v
    apply Fintype.linearIndependent_iff.mpr
    intro d hd i
    have hSum : (∑ k : Fin 6, K.subtype (d k) * (W k).2.integralOne) = 0 := by
      change (∑ k : Fin 6, d k • (W k).2.integralOne) = 0
      simpa only [map_sum, map_smul, map_zero, hEval] using congrArg E hd
    have hZero := sum_periodCoefficients_eq_zero_imp K.subtype hy
      (fun k => (W k).2.integralOne) h0 hW d hSum
    exact congrFun hZero i
  · intro i
    exact compactPeriodInverseHomologyProjection_eigen K b t.points hp z hz _

#print axioms exists_certified_independent_compactHomologyCycles

end

end MumfordUpstream.CubicAmbientTopology
