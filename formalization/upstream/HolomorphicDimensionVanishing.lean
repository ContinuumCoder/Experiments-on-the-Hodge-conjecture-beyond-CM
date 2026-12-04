import MumfordUpstream.ComplexCovectorType
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HolomorphicPullback
import OAI.Analysis.DifferentialForms.Manifold.ChartEquiv

/-! # Native holomorphic de Rham forms vanish above the complex dimension -/

namespace MumfordUpstream.HolomorphicDimensionVanishing

open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

theorem holomorphicForms_eq_zero_of_finrank_lt {n : ℕ} (h : Module.finrank ℂ E < n)
    (form : Holomorphic.DeRhamComplex.forms E M n) : form = 0 := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective n
  apply Subtype.ext
  funext x
  let raw : Algebra.RawManifoldForm E M n := (Holomorphic.DeRhamComplex.inclusion E M n form).val
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have he : e ∈ atlas E M := chart_mem_atlas E x
  have hpure : Bidegree.HasBidegree E n 0 (raw.inChart e (e x)) :=
    form.val.hasBidegree_inChart e he (e.map_source hx)
  have hz := MumfordUpstream.ComplexCovectorType.pure_eq_zero_of_finrank_lt h _ hpure
  have hh := Algebra.RawManifoldForm.fromChart_inChart_apply e he raw hx
  change raw x = 0
  rw [← hh]
  apply ContinuousAlternatingMap.ext
  intro v
  change raw.inChart e (e x) (fun i => Charts.chartTangentMap e x (v i)) = 0
  rw [hz]
  rfl

#print axioms holomorphicForms_eq_zero_of_finrank_lt

end

end MumfordUpstream.HolomorphicDimensionVanishing
