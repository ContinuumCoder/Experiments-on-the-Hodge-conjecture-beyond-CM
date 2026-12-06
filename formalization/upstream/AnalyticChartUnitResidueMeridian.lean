import MumfordUpstream.AnalyticHolomorphicChartResidue
import MumfordUpstream.NormalChartMeridianScaling

/-! The explicit native logarithmic generator has residue one and
its smooth realization is exactly the normalized ordinary meridian
multiplied by its period. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace ContinuousAlternatingMap
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def chartUnitResidue : Form E 0 := constOfIsEmptyLIE (𝕜 := ℂ) (E := E) (F := ℂ) (ι := Fin 0) (1 : ℂ)

def chartMeridianNumerator : E × ℂ → Form (E × ℂ) 1 :=
  normalAnalyticNumerator (fun _ => 0) (fun _ => chartUnitResidue)

theorem chartMeridianNumerator_analytic (V : Opens (E × ℂ)) :
    AnalyticOnNhd ℂ (chartMeridianNumerator (E := E)) V :=
  fun _ _ => normalAnalyticNumerator_analyticAt analyticAt_const analyticAt_const

theorem chartMeridianNumerator_residue (V : Opens (E × ℂ)) :
    analyticHolomorphicNormalResidue V 0 chartMeridianNumerator (chartMeridianNumerator_analytic V) =
      analyticChartHolomorphicForm (normalZeroOpen V) 0 (fun _ => chartUnitResidue) (fun _ _ => analyticAt_const) := by
  apply analyticChartHolomorphicForm_congr
  intro x _
  exact normalAnalyticNumerator_normal (fun _ => 0) (fun _ => chartUnitResidue) (x,0)

theorem chartMeridianFraction_eq_period_pullback (V : Opens (E × ℂ)) :
    holomorphicChartFraction V 1 chartMeridianNumerator (chartMeridianNumerator_analytic V) =
      κ • Holomorphic.HolomorphicPullback.pullback (normalCoordinateProjection V)
        (normalCoordinateProjection_smooth V) 1 normalizedHolomorphicMeridian := by
  let P := normalChartPuncturedOpen V
  let b : Form E 0 := chartUnitResidue
  have hb : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients (fun _ : E × ℂ => 0) (fun _ => b)) P :=
    fun _ hz => logarithmicFormOfCoefficients_analyticAt hz.2 analyticAt_const analyticAt_const
  have h : holomorphicChartFraction V 1 chartMeridianNumerator (chartMeridianNumerator_analytic V) =
      analyticChartHolomorphicForm P 1 (logarithmicFormOfCoefficients (fun _ => 0) (fun _ => b)) hb := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    exact normalAnalyticNumerator_fraction (fun _ => 0) (fun _ => b) hz.2
  rw [h]
  apply Holomorphic.HolomorphicPullback.inclusion_injective 1
  rw [(Holomorphic.DeRhamComplex.inclusion (E × ℂ) P 1).map_smul,
    Holomorphic.HolomorphicPullback.pullback_inclusion,
    normalizedHolomorphicMeridian_inclusion]
  have hR := analyticNormalConstantForm_eq_scaledMeridian V b hb
  change _ = (κ * (1 : ℂ)) • _ at hR
  rw [mul_one] at hR
  exact hR

#print axioms chartMeridianNumerator_residue
#print axioms chartMeridianFraction_eq_period_pullback

end
end MumfordUpstream.LogarithmicMeridian
