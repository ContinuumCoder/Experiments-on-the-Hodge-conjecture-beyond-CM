import MumfordUpstream.NativeChartLogarithmicNumerator

/-! Exterior differentiation of the actual native holomorphic fraction
again has a numerator in the ordinary restriction kernel. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

theorem analyticChartLogarithmicDifferential_eq_numerator_fraction (V : Opens (E × ℂ)) (n : ℕ)
    (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V) :
    let U := normalChartPuncturedOpen V
    let ℓ := logarithmicFormOfCoefficients a b
    let hℓ : AnalyticOnNhd ℂ ℓ U := fun z hz =>
      logarithmicFormOfCoefficients_analyticAt hz.2 (ha z hz.1) (hb z hz.1)
    let a' := tangentialExtDeriv a
    let b' := logarithmicNormalDifferential a b
    let N := normalAnalyticNumerator a' b'
    let hN : AnalyticOnNhd ℂ N V := fun z hz => normalAnalyticNumerator_analyticAt
      (tangentialExtDeriv_analyticAt (ha z hz)) (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz))
    let hF : AnalyticOnNhd ℂ (fun z => z.2⁻¹ • N z) U := fun z hz =>
      (analyticAt_snd.inv hz.2).smul (hN z hz.1)
    nativeNormalZeroRestriction V (n+2) (analyticChartHolomorphicForm V (n+2) N hN) = 0 ∧
      Holomorphic.DeRhamComplex.differential (E × ℂ) U (n+1) (analyticChartHolomorphicForm U (n+1) ℓ hℓ) =
        analyticChartHolomorphicForm U (n+2) (fun z => z.2⁻¹ • N z) hF := by
  intro U ℓ hℓ a' b' N hN hF
  constructor
  · exact (nativeNormalZeroRestriction_eq_zero_iff V (n+2) N hN).mpr
      (fun z _ => normalAnalyticNumerator_tangential_zero a' b' z)
  · rw [analyticChartHolomorphicForm_d]
    apply analyticChartHolomorphicForm_congr
    intro z hz
    exact (extDeriv_logarithmicFormOfCoefficients hz.2 (ha z hz.1) (hb z hz.1)).trans
      (normalAnalyticNumerator_fraction a' b' hz.2).symm

#print axioms analyticChartLogarithmicDifferential_eq_numerator_fraction

end
end MumfordUpstream.LogarithmicMeridian
