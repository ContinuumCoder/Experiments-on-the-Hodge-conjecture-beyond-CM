import MumfordUpstream.NativeClosedLogChartCoefficients
import MumfordUpstream.AnalyticChartUnitResidueMeridian

/-! A genuinely closed logarithmic one-form on the punctured chart
is locally an ordinary exact form plus its constant normal residue. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Topology ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

private theorem chartHolomorphicForm_add (V : Opens E) (n : ℕ) (a b : E → Form E n)
    (ha : AnalyticOnNhd ℂ a V) (hb : AnalyticOnNhd ℂ b V) :
    analyticChartHolomorphicForm V n (fun z => a z + b z) (fun z hz => (ha z hz).add (hb z hz)) =
      analyticChartHolomorphicForm V n a ha + analyticChartHolomorphicForm V n b hb := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective n
  rw [map_add,analyticChartHolomorphicForm_inclusion,analyticChartHolomorphicForm_inclusion,
    analyticChartHolomorphicForm_inclusion]
  apply Algebra.SmoothManifoldForm.ext
  intro z
  rw [Algebra.SmoothManifoldForm.add_apply,OpenEquivalence.smoothOpenManifoldEquiv_apply,
    OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenEquivalence.smoothOpenManifoldEquiv_apply]
  rfl

theorem nativeClosedLogChartDegreeOne (V : Opens (E × ℂ))
    (W : E × ℂ → Form (E × ℂ) 1) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V 1 (analyticChartHolomorphicForm V 1 W hW) = 0)
    (hD : Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) 1
      (holomorphicChartFraction V 1 W hW) = 0)
    (x : normalZeroOpen V) :
    ∃ U : Opens (E × ℂ), ∃ hU : U ≤ V, (x.val,(0 : ℂ)) ∈ U ∧
      ∃ u : E × ℂ → Form (E × ℂ) 0, ∃ hu : AnalyticOnNhd ℂ u U,
        let P := normalChartPuncturedOpen U
        let b := ambientNormalCoefficient (W (x.val,0))
        let L := logarithmicFormOfCoefficients (fun _ : E × ℂ => 0) (fun _ => b)
        let hL : AnalyticOnNhd ℂ L P := fun _ hz =>
          logarithmicFormOfCoefficients_analyticAt hz.2 analyticAt_const analyticAt_const
        holomorphicChartFraction U 1 W (fun z hz => hW z (hU hz)) =
          Holomorphic.DeRhamComplex.differential (E × ℂ) P 0
            (analyticChartHolomorphicForm P 0 u (fun z hz => hu z hz.1)) +
          analyticChartHolomorphicForm P 1 L hL := by
  obtain ⟨a,b,ha,hb,hW₀,hcl⟩ := nativeClosedLogChartCoefficients V 0 W hW hK hD
  have hC : ∀ᶠ z in 𝓝 (x.val,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z :=
    (V.isOpen.eventually_mem x.property).mono (fun _ hz => hcl _ hz)
  obtain ⟨p,hp,hP⟩ := logarithmicFormGerm_degreeOne_model x.val a b
    (ha _ x.property) (hb _ x.property) hC
  have hNhd := (V.isOpen.eventually_mem x.property).and (hp.eventually_analyticAt.and hP)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hNhd
  let U : Opens (E × ℂ) := ⟨Metric.ball (x.val,(0 : ℂ)) r,Metric.isOpen_ball⟩
  have hU : U ≤ V := fun _ hz => (hs hz).1
  let u (z : E × ℂ) := ambientHorizontalExtension (p z)
  have hu : AnalyticOnNhd ℂ u U := fun _ hz => ambientHorizontalExtension_analyticAt (hs hz).2.1
  have hb₀ : b (x.val,0) = ambientNormalCoefficient (W (x.val,0)) :=
    (normalAnalyticNumerator_normal a b (x.val,0)).symm.trans
      (congrArg ambientNormalCoefficient (hW₀ _ x.property))
  refine ⟨U,hU,Metric.mem_ball_self hr,u,hu,?_⟩
  dsimp only
  rw [analyticChartHolomorphicForm_d,← chartHolomorphicForm_add]
  apply analyticChartHolomorphicForm_congr
  intro z hz
  change z.2⁻¹ • W z = extDeriv u z + logarithmicFormOfCoefficients (fun _ => 0)
    (fun _ => ambientNormalCoefficient (W (x.val,0))) z
  rw [← hb₀]
  exact ((congrArg (z.2⁻¹ • ·) (hW₀ z (hU hz.1)).symm).trans
    (normalAnalyticNumerator_fraction a b hz.2)).trans ((hs hz.1).2.2 hz.2)

#print axioms nativeClosedLogChartDegreeOne

end
end MumfordUpstream.LogarithmicMeridian
