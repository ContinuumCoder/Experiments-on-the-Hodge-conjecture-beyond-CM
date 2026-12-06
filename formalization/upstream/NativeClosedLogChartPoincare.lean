import MumfordUpstream.NativeClosedLogChartCoefficients

/-! Every genuinely closed native logarithmic fraction in degree
at least two has a native logarithmic primitive after shrinking the chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Topology ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

private abbrev Form (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ) := F [⋀^Fin n]→L[ℂ] ℂ

theorem nativeClosedLogChartPoincare (V : Opens (E × ℂ)) (n : ℕ)
    (W : E × ℂ → Form (E × ℂ) (n+2)) (hW : AnalyticOnNhd ℂ W V)
    (hK : nativeNormalZeroRestriction V (n+2) (analyticChartHolomorphicForm V (n+2) W hW) = 0)
    (hD : Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+2)
      (holomorphicChartFraction V (n+2) W hW) = 0)
    (x : normalZeroOpen V) :
    ∃ U : Opens (E × ℂ), ∃ hU : U ≤ V, (x.val,(0 : ℂ)) ∈ U ∧
      ∃ N : E × ℂ → Form (E × ℂ) (n+1), ∃ hN : AnalyticOnNhd ℂ N U,
        nativeNormalZeroRestriction U (n+1) (analyticChartHolomorphicForm U (n+1) N hN) = 0 ∧
        Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen U) (n+1)
          (holomorphicChartFraction U (n+1) N hN) =
            holomorphicChartFraction U (n+2) W (fun z hz => hW z (hU hz)) := by
  obtain ⟨a,b,ha,hb,hW₀,hcl⟩ := nativeClosedLogChartCoefficients V (n+1) W hW hK hD
  have hC : ∀ᶠ z in 𝓝 (x.val,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z :=
    (V.isOpen.eventually_mem x.property).mono (fun _ hz => hcl _ hz)
  obtain ⟨a',b',ha',hb',hP⟩ := exists_logarithmicFormLocalPrimitive n x.val a b
    (ha _ x.property) (hb _ x.property) hC
  have hNhd := ((V.isOpen.eventually_mem x.property).and ha'.eventually_analyticAt).and
    (hb'.eventually_analyticAt.and hP)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hNhd
  let U : Opens (E × ℂ) := ⟨Metric.ball (x.val,(0 : ℂ)) r,Metric.isOpen_ball⟩
  have hU : U ≤ V := fun _ hz => (hs hz).1.1
  have hA : AnalyticOnNhd ℂ a' U := fun _ hz => (hs hz).1.2
  have hB : AnalyticOnNhd ℂ b' U := fun _ hz => (hs hz).2.1
  let N := normalAnalyticNumerator a' b'
  have hN : AnalyticOnNhd ℂ N U := fun z hz => normalAnalyticNumerator_analyticAt (hA z hz) (hB z hz)
  refine ⟨U,hU,Metric.mem_ball_self hr,N,hN,
    (nativeNormalZeroRestriction_eq_zero_iff U (n+1) N hN).mpr (fun y _ => normalAnalyticNumerator_tangential_zero a' b' y),
    ?_⟩
  let U' := normalChartPuncturedOpen U
  let L := logarithmicFormOfCoefficients a' b'
  have hL : AnalyticOnNhd ℂ L U' := fun z hz =>
    logarithmicFormOfCoefficients_analyticAt hz.2 (hA z hz.1) (hB z hz.1)
  have hF : holomorphicChartFraction U (n+1) N hN = analyticChartHolomorphicForm U' (n+1) L hL := by
    apply analyticChartHolomorphicForm_congr
    intro z hz
    exact normalAnalyticNumerator_fraction a' b' hz.2
  rw [hF,analyticChartHolomorphicForm_d]
  apply analyticChartHolomorphicForm_congr
  intro z hz
  exact ((hs hz.1).2.2 hz.2).trans
    ((normalAnalyticNumerator_fraction a b hz.2).symm.trans (congrArg (z.2⁻¹ • ·) (hW₀ z (hU hz.1))))

#print axioms nativeClosedLogChartPoincare

end
end MumfordUpstream.LogarithmicMeridian
