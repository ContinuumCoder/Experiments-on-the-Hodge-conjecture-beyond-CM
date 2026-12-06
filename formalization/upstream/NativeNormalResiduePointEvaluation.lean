import MumfordUpstream.NativeHolomorphicNormalResidue
import MumfordUpstream.HolomorphicFormPointEvaluation

/-! Normal contraction evaluated on an arbitrary tangent tuple. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

theorem analyticChartHolomorphicForm_eval (V : Opens E) (n : ℕ)
    (W : E → E [⋀^Fin n]→L[ℂ] ℂ) (hW : AnalyticOnNhd ℂ W V) (x : V) (v : Fin n → E) :
    holomorphicFormPointEvaluation n x (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i))
      (analyticChartHolomorphicForm V n W hW) = W x v := by
  change Holomorphic.DeRhamComplex.inclusion E V n (analyticChartHolomorphicForm V n W hW) x
    (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i)) = _
  rw [analyticChartHolomorphicForm_inclusion, OpenEquivalence.smoothOpenManifoldEquiv_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hv : (⇑(OpenEquivalence.openTangentEquiv x)) ∘
      (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i)) = v :=
    funext (fun i => (OpenEquivalence.openTangentEquiv x).apply_symm_apply (v i))
  have h := congrArg (fun z : Fin n → E => (analyticChartSmoothForm V n W hW) x z) hv
  exact h

theorem nativeHolomorphicNormalResidue_eval (V : Opens (E × ℂ)) (n : ℕ)
    (a : Holomorphic.DeRhamComplex.forms (E × ℂ) V (n+1))
    (x : normalZeroOpen V) (v : Fin n → E) :
    let y : V := ⟨(x.val,(0 : ℂ)),x.property⟩
    let w : Fin (n+1) → E × ℂ := Fin.cons (0,1) (fun i => (v i,0))
    holomorphicFormPointEvaluation n x (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i))
      (nativeHolomorphicNormalResidue V n a) =
      holomorphicFormPointEvaluation (n+1) y
        (fun i => (OpenEquivalence.openTangentEquiv y).symm (w i)) a := by
  intro y w
  obtain ⟨W,hW,h⟩ := exists_analyticChartHolomorphicCoefficients V (n+1) a
  rw [← h,nativeHolomorphicNormalResidue_of_coefficients]
  change holomorphicFormPointEvaluation n x (fun i => (OpenEquivalence.openTangentEquiv x).symm (v i))
    (analyticChartHolomorphicForm (normalZeroOpen V) n
      (fun y : E => ambientNormalCoefficient (W (y,0))) _) = _
  rw [analyticChartHolomorphicForm_eval,analyticChartHolomorphicForm_eval]
  rfl

#print axioms nativeHolomorphicNormalResidue_eval

end
end MumfordUpstream.LogarithmicMeridian
