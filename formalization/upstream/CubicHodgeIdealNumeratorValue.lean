import MumfordUpstream.CubicAnalyticNewton
import MumfordUpstream.CubicSphereBoxHolomorphicPole

/-! The first Newton Hodge ideal condition is actual pointwise vanishing
of the holomorphic top-form numerator in a coordinate chart. -/

namespace MumfordUpstream.CubicAnalyticJets

open TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff

noncomputable section

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

/-- The value in the analytic local ring gives the actual form value in
the native holomorphic de Rham complex, after trivializing the volume. -/
theorem scalarCoordinateTopNumerator_vanishes_of_doublePoleNewtonIdeal
    (V : Opens (Coordinates 5)) (a : Coordinates 5 → ℂ)
    (ha : ContDiffOn ℂ ∞ a (V : Set (Coordinates 5))) (x : V)
    (f g : OriginGerm 5) (hf : f ∈ (originIdeal 5) ^ 2)
    (hValue : valueHom 0 g = a x.val) (hg : g ∈ analyticDoublePoleNewtonIdeal f) :
    Holomorphic.DeRhamComplex.inclusion (Coordinates 5) V 5
      (scalarCoordinateHolomorphicForm V a ha) x = 0 := by
  have hz : a x.val = 0 := by
    rw [analyticDoublePoleNewtonIdeal_eq_originIdeal hf, mem_originIdeal] at hg
    exact hValue.symm.trans hg
  apply ContinuousAlternatingMap.ext
  intro v
  rw [scalarCoordinateHolomorphicForm_eval, hz, zero_mul]
  rfl

#print axioms scalarCoordinateTopNumerator_vanishes_of_doublePoleNewtonIdeal

end
end MumfordUpstream.CubicAnalyticJets

