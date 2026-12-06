import MumfordUpstream.AnalyticChartHolomorphicFraction
import MumfordUpstream.NativeChartLogarithmicNumerator

/-! A native holomorphic form on a normal chart is determined by its
ordinary restriction to the punctured normal chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]

local notation "E" => N × ℂ
local notation "P" => normalChartPuncturedOpen

private theorem punctured_subset_chart (V : Opens E) : P V ≤ V := fun _ h => h.1

theorem puncturedChartRestriction_dense (V : Opens E) :
    DenseRange (Opens.inclusion (punctured_subset_chart V)) := by
  let T : Set E := {z | z.2 ≠ 0}
  have hT : Dense T := by
    have hD : Dense ((Set.univ : Set N) ×ˢ ({(0 : ℂ)} : Set ℂ)ᶜ) :=
      dense_univ.prod (dense_compl_singleton 0)
    have hsub : ((Set.univ : Set N) ×ˢ ({(0 : ℂ)} : Set ℂ)ᶜ) ⊆ T := by
      intro x hx h
      exact (Set.mem_prod.mp hx).2 (Set.mem_singleton_iff.mpr h)
    exact hD.mono hsub
  have ht := hT.preimage (V.isOpenEmbedding'.isOpenMap)
  refine ht.mono ?_
  intro x hx
  refine ⟨⟨x, x.property, hx⟩,?_⟩
  rfl

theorem holomorphicPuncturedChart_pullback_injective (V : Opens E) (q : ℕ) :
    Function.Injective (Holomorphic.HolomorphicPullback.pullback
      (Opens.inclusion (punctured_subset_chart V))
      (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) (punctured_subset_chart V)) q) := by
  let r := Holomorphic.HolomorphicPullback.pullback
    (Opens.inclusion (punctured_subset_chart V))
    (contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) (punctured_subset_chart V)) q
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨a,ha,rfl⟩ := exists_analyticChartHolomorphicCoefficients V q w
  change r (analyticChartHolomorphicForm V q a ha) = 0 at hw
  have hw' : analyticChartHolomorphicForm (P V) q a (fun x hx => ha x hx.1) = 0 :=
    (analyticChartHolomorphicForm_restrict (P V) V (punctured_subset_chart V) q a ha).symm.trans hw
  have hz := (analyticChartHolomorphicForm_eq_zero_iff (P V) q a (fun x hx => ha x hx.1)).mp hw'
  apply (analyticChartHolomorphicForm_eq_zero_iff V q a ha).mpr
  intro x hx
  let S : Set V := {y | a y.val = 0}
  have hS : IsClosed S := isClosed_eq (ha.continuousOn.domRestrict) continuous_const
  have hsub : Set.range (Opens.inclusion (punctured_subset_chart V)) ⊆ S := by
    rintro _ ⟨z,rfl⟩
    exact hz z.val z.property
  exact closure_minimal hsub hS (puncturedChartRestriction_dense V ⟨x,hx⟩)

#print axioms holomorphicPuncturedChart_pullback_injective

end
end MumfordUpstream.LogarithmicMeridian
