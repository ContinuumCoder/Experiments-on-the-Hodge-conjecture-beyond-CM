import MumfordUpstream.NativeChartLogFractionDifferential

/-! The native residue along the zero normal coordinate and its sign
under exterior differentiation. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

theorem chartNormalResidueCoefficient_analytic (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V) :
    AnalyticOnNhd ℂ (fun x : E => ambientNormalCoefficient (W (x,0))) (normalZeroOpen V) := by
  intro x hx
  have h0 : AnalyticAt ℂ (fun y : E => (y,(0 : ℂ))) x := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f := fun y : E => (y,(0 : ℂ)))
    (ambientNormalCoefficient_analyticAt (hW (x,0) hx)) h0

def analyticHolomorphicNormalResidue (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+1)) (hW : AnalyticOnNhd ℂ W V) :
    Holomorphic.DeRhamComplex.forms E (normalZeroOpen V) n :=
  analyticChartHolomorphicForm (normalZeroOpen V) n
    (fun x : E => ambientNormalCoefficient (W (x,0))) (chartNormalResidueCoefficient_analytic V n W hW)

theorem analyticChartHolomorphicForm_neg (V : Opens E) (n : ℕ) (a : E → Form E n)
    (hA : AnalyticOnNhd ℂ a V) :
    analyticChartHolomorphicForm V n (fun x => -a x) (fun x hx => (hA x hx).neg) =
      -analyticChartHolomorphicForm V n a hA := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective n
  rw [map_neg,analyticChartHolomorphicForm_inclusion,analyticChartHolomorphicForm_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  rw [Algebra.SmoothManifoldForm.neg_apply,OpenEquivalence.smoothOpenManifoldEquiv_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply]
  rfl

theorem normalAnalyticNumerator_normal {n : ℕ}
    (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n) (z : E × ℂ) :
    ambientNormalCoefficient (normalAnalyticNumerator a b z) = b z := by
  have hAdd (u v : Form (E × ℂ) (n+1)) : ambientNormalCoefficient (u+v) =
      ambientNormalCoefficient u + ambientNormalCoefficient v := by ext w; rfl
  have hSmul (r : ℂ) (u : Form (E × ℂ) (n+1)) : ambientNormalCoefficient (r • u) =
      r • ambientNormalCoefficient u := by ext w; rfl
  have hZero : z.2 • (0 : Form E n) = 0 := by
    ext v
    exact mul_zero _
  rw [normalAnalyticNumerator,hAdd,hSmul,ambientNormalCoefficient_horizontalExtension,hZero,zero_add,
    ambientNormalCoefficient_verticalExtension]

theorem analyticHolomorphicNormalResidue_differential (V : Opens (E × ℂ)) (n : ℕ)
    (a : E × ℂ → Form E (n+1)) (b : E × ℂ → Form E n)
    (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V) :
    let W := normalAnalyticNumerator a b
    let hW : AnalyticOnNhd ℂ W V := fun z hz => normalAnalyticNumerator_analyticAt (ha z hz) (hb z hz)
    let W' := normalAnalyticNumerator (tangentialExtDeriv a) (logarithmicNormalDifferential a b)
    let hW' : AnalyticOnNhd ℂ W' V := fun z hz => normalAnalyticNumerator_analyticAt
      (tangentialExtDeriv_analyticAt (ha z hz)) (logarithmicNormalDifferential_analyticAt (ha z hz) (hb z hz))
    analyticHolomorphicNormalResidue V (n+1) W' hW' =
      -Holomorphic.DeRhamComplex.differential E (normalZeroOpen V) n
        (analyticHolomorphicNormalResidue V n W hW) := by
  intro W hW W' hW'
  let B (x : E) := b (x,0)
  have hB : AnalyticOnNhd ℂ B (normalZeroOpen V) := by
    intro x hx
    have h0 : AnalyticAt ℂ (fun y : E => (y,(0 : ℂ))) x := analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (f := fun y : E => (y,(0 : ℂ))) (hb (x,0) hx) h0
  have hR : analyticHolomorphicNormalResidue V n W hW =
      analyticChartHolomorphicForm (normalZeroOpen V) n B hB := by
    apply analyticChartHolomorphicForm_congr
    intro x _
    exact normalAnalyticNumerator_normal a b (x,0)
  rw [hR,analyticChartHolomorphicForm_d,← analyticChartHolomorphicForm_neg]
  apply analyticChartHolomorphicForm_congr
  intro x _
  change ambientNormalCoefficient (W' (x,0)) = -extDeriv B x
  rw [show ambientNormalCoefficient (W' (x,0)) = logarithmicNormalDifferential a b (x,0)
    from normalAnalyticNumerator_normal (tangentialExtDeriv a) (logarithmicNormalDifferential a b) (x,0)]
  change (0 : ℂ) • fderiv ℂ a (x,0) (0,1) - extDeriv B x = -extDeriv B x
  have hZero : (0 : ℂ) • (fderiv ℂ a (x,0) (0,1) : Form E (n+1)) = 0 := by
    ext v
    exact zero_mul _
  rw [hZero,zero_sub]

#print axioms analyticHolomorphicNormalResidue_differential

end
end MumfordUpstream.LogarithmicMeridian
