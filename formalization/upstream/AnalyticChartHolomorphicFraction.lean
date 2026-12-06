import MumfordUpstream.AnalyticChartHolomorphicPullback
import MumfordUpstream.HolomorphicNormalChartCoefficients
import OAI.AlgebraicGeometry.Comparison.Betti.ManifoldHolomorphicModules

/-! The quotient by the normal coordinate on its nonzero open is
computed on the complex alternating coefficients of a holomorphic form. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]

def chartNormalCoordinate (V : Opens (N × ℂ)) : C^∞⟮𝓘(ℂ,N × ℂ), V; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => x.val.2, (ContinuousLinearMap.snd ℂ N ℂ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

local notation "E" => N × ℂ
local notation "P" => normalChartPuncturedOpen

theorem chartNormalCoordinate_smul_analyticChartHolomorphicForm (V : Opens E) (q : ℕ)
    (a : E → E [⋀^Fin q]→L[ℂ] ℂ) (ha : AnalyticOnNhd ℂ a V) :
    chartNormalCoordinate V • analyticChartHolomorphicForm V q a ha =
      analyticChartHolomorphicForm V q (fun x => x.2 • a x) (fun x hx => analyticAt_snd.smul (ha x hx)) := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  rw [analyticChartHolomorphicForm_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  rw [ManifoldHolomorphicModules.manifoldFormsFunctionModule_apply,analyticChartHolomorphicForm_inclusion,
    OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenEquivalence.smoothOpenManifoldEquiv_apply]
  rfl

theorem chartNormalCoordinate_punctured_smul_injective (V : Opens E) (q : ℕ) :
    Function.Injective (fun a : Holomorphic.DeRhamComplex.forms E (P V) q => chartNormalCoordinate (P V) • a) := by
  intro a b h
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  apply Algebra.SmoothManifoldForm.ext
  intro x
  have h' := congrArg (fun z => Holomorphic.DeRhamComplex.inclusion E (P V) q z x) h
  rw [ManifoldHolomorphicModules.manifoldFormsFunctionModule_apply,
    ManifoldHolomorphicModules.manifoldFormsFunctionModule_apply] at h'
  exact (smul_right_injective _ x.property.2) h'

theorem analyticChartHolomorphicForm_restrict (U V : Opens E) (h : U ≤ V) (q : ℕ)
    (a : E → E [⋀^Fin q]→L[ℂ] ℂ) (ha : AnalyticOnNhd ℂ a V) :
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h) q (analyticChartHolomorphicForm V q a ha) =
      analyticChartHolomorphicForm U q a (fun x hx => ha x (h hx)) := by
  change Holomorphic.HolomorphicPullback.pullback
    (coordinateOpenMap (ContinuousLinearMap.id ℂ E) U V (fun _ hx => h hx)) _ q _ = _
  rw [analyticChartHolomorphicForm_pullback_linear]
  apply analyticChartHolomorphicForm_congr
  intro x hx
  ext v
  rfl

/-- The multiplication identity with the ambient numerator determines
the actual holomorphic differential on the punctured chart. -/
theorem analyticChartHolomorphicFraction_eq (V : Opens E) (q : ℕ)
    (a : E → E [⋀^Fin q]→L[ℂ] ℂ) (ha : AnalyticOnNhd ℂ a V)
    (b : Holomorphic.DeRhamComplex.forms E (P V) q)
    (h : chartNormalCoordinate (P V) • b =
      Holomorphic.HolomorphicPullback.pullback (Opens.inclusion (show P V ≤ V from fun _ hx => hx.1))
        (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) (show P V ≤ V from fun _ hx => hx.1)) q
        (analyticChartHolomorphicForm V q a ha)) :
    b = analyticChartHolomorphicForm (P V) q (fun x => x.2⁻¹ • a x)
      (fun x hx => (analyticAt_snd.inv hx.2).smul (ha x hx.1)) := by
  apply chartNormalCoordinate_punctured_smul_injective V q
  change chartNormalCoordinate (P V) • b = chartNormalCoordinate (P V) • _
  rw [h,analyticChartHolomorphicForm_restrict,chartNormalCoordinate_smul_analyticChartHolomorphicForm]
  apply analyticChartHolomorphicForm_congr
  intro x hx
  change a x = x.2 • x.2⁻¹ • a x
  rw [smul_smul,mul_inv_cancel₀ hx.2,one_smul]

#print axioms analyticChartHolomorphicFraction_eq

end
end MumfordUpstream.LogarithmicMeridian
