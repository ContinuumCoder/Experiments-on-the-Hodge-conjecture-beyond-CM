import OAI.AlgebraicGeometry.Comparison.Betti.Pure.CovectorComplexEquiv
import OAI.Analysis.DifferentialForms.Manifold.PurePullback
import OAI.Analysis.DifferentialForms.Manifold.ChartEquiv

/-! The restriction of a smooth (p,0) form to a holomorphic stratum of
complex dimension less than p is the zero smooth form. -/

namespace MumfordUpstream.PureFormBelowDimension

open OAI
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree
open OAI.AlgebraicGeometry.Comparison.Betti.Pure.CovectorComplexEquiv.Holomorphic
open scoped _root_.Manifold ContDiff

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  [FiniteDimensional ℂ E]

theorem pureCovector_eq_zero_of_finrank_lt (p : ℕ) (hp : Module.finrank ℂ E < p)
    (form : Bidegree.pureBidegreeSubmodule E p 0) :
    form = 0 := by
  apply (pureCovectorComplexEquiv E p).injective
  rw [map_zero]
  ext v
  let m := pureCovectorComplexEquiv E p form
  change m.toAlternatingMap v = 0
  refine m.toAlternatingMap.map_linearDependent v fun hv => ?_
  have h := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  omega

/-- Vanishing of the actual smooth form follows by testing in its charts. -/
theorem pureManifoldForm_eq_zero_of_finrank_lt (p : ℕ) (hp : Module.finrank ℂ E < p)
    (form : SmoothManifoldForm E M (p + 0)) (hform : form ∈ pureManifoldFormSubmodule E M p 0) :
    form = 0 := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt E x
  have he := chart_mem_atlas E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hval := congrArg Subtype.val
    (pureCovector_eq_zero_of_finrank_lt p hp
      (⟨form.val.inChart e (e x), hform e he (e x) (e.map_source hx)⟩ :
        Bidegree.pureBidegreeSubmodule E p 0))
  change form.val.inChart e (e x) = 0 at hval
  change form.val x = 0
  rw [← RawManifoldForm.fromChart_inChart_apply e he form.val hx]
  simp [RawManifoldForm.fromChart, hval]
  ext v
  rfl

/-- The actual holomorphic pullback is zero in complex dimension below the
holomorphic degree. -/
theorem holomorphicPullback_eq_zero_of_finrank_lt (p : ℕ) (hp : Module.finrank ℂ E < p)
    (g : M → N) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ g)
    (form : SmoothManifoldForm F N (p + 0)) (hform : form ∈ pureManifoldFormSubmodule F N p 0) :
    SmoothManifoldForm.pullback g (Holomorphic.contMDiff_real_of_complex hg) form = 0 :=
  pureManifoldForm_eq_zero_of_finrank_lt p hp _
    (PurePullback.complexPullback_mem_pureManifoldForm g hg hform)

#print axioms holomorphicPullback_eq_zero_of_finrank_lt

end
end MumfordUpstream.PureFormBelowDimension
