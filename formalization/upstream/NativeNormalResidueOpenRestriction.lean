import MumfordUpstream.NativeNormalResiduePointEvaluation
import MumfordUpstream.AnalyticChartHolomorphicFraction

/-! Evaluation on an open normal chart and native residue retain their
values after shrinking the chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

private theorem holomorphicChartForm_restrict {U V : Opens E} (h : U ≤ V) (n : ℕ)
    (W : E → E [⋀^Fin n]→L[ℂ] ℂ) (hW : AnalyticOnNhd ℂ W V) :
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
      (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h) n (analyticChartHolomorphicForm V n W hW) =
        analyticChartHolomorphicForm U n W (fun x hx => hW x (h hx)) := by
  change Holomorphic.HolomorphicPullback.pullback
    (coordinateOpenMap (ContinuousLinearMap.id ℂ E) U V (fun _ hx => h hx)) _ n _ = _
  rw [analyticChartHolomorphicForm_pullback_linear]
  apply analyticChartHolomorphicForm_congr
  intro x hx
  ext v
  rfl

variable [FiniteDimensional ℝ E]

theorem holomorphicModelPointEvaluation_restrict {U V : Opens E} (h : U ≤ V)
    (n : ℕ) (a : Holomorphic.DeRhamComplex.forms E V n) (x : U) (v : Fin n → E) :
    holomorphicFormPointEvaluation n x (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i))
      (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h) n a) =
    holomorphicFormPointEvaluation n (Opens.inclusion h x)
      (fun i => (OpenEquivalence.openTangentEquiv (Opens.inclusion h x)).symm (v i)) a := by
  obtain ⟨W,hW,rfl⟩ := exists_analyticChartHolomorphicCoefficients V n a
  rw [holomorphicChartForm_restrict,analyticChartHolomorphicForm_eval,
    analyticChartHolomorphicForm_eval]

theorem nativeHolomorphicNormalResidue_restrict {U V : Opens (E × ℂ)} (h : U ≤ V)
    (n : ℕ) (a : Holomorphic.DeRhamComplex.forms (E × ℂ) V (n+1)) :
    let h' : normalZeroOpen U ≤ normalZeroOpen V := fun _ hz => h hz
    nativeHolomorphicNormalResidue U n
      (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
        (contMDiff_inclusion (I := 𝓘(ℂ,E × ℂ)) (n := ∞) h) (n+1) a) =
      Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h')
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h') n (nativeHolomorphicNormalResidue V n a) := by
  intro h'
  obtain ⟨W,hW,rfl⟩ := exists_analyticChartHolomorphicCoefficients V (n+1) a
  rw [analyticChartHolomorphicForm_restrict,nativeHolomorphicNormalResidue_of_coefficients,
    nativeHolomorphicNormalResidue_of_coefficients]
  change analyticChartHolomorphicForm (normalZeroOpen U) n
    (fun x : E => ambientNormalCoefficient (W (x,0))) _ =
      Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h')
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h') n
        (analyticChartHolomorphicForm (normalZeroOpen V) n
          (fun x : E => ambientNormalCoefficient (W (x,0))) _)
  exact (holomorphicChartForm_restrict h' _ _ _).symm

#print axioms holomorphicModelPointEvaluation_restrict
#print axioms nativeHolomorphicNormalResidue_restrict

end
end MumfordUpstream.LogarithmicMeridian
