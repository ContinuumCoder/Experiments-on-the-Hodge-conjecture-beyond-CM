import MumfordUpstream.GermSupportedSmoothRepresentative
import MumfordUpstream.SmoothFormBettiNeighborhood
import OAI.AlgebraicGeometry.Comparison.Betti.IntegratedSingularDerivedClass

/-! The closed restriction map on constant coefficients computes actual
support for ordinary Betti classes on a compact complex manifold. -/

namespace Mumford.GermSupportedBettiKernel

open OAI CategoryTheory CategoryTheory.Abelian Topology TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.SingularExtNaturality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold Algebra
open GermSupportedSmoothRepresentative SmoothFormBettiNeighborhood
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [StronglyLocallyContractibleSpace M] [MetrizableSpace M]

local instance : HasDerivedCategory.{1} (ComplexSheaves (TopCat.of M)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (ComplexSheaves (TopCat.of M)) := hasExt_of_hasDerivedCategory _

theorem singularLocallyConstantExtEquiv_bettiClass (n : ℕ) (β : SmoothManifoldForm E M n)
    (hβ : SmoothManifoldForm.d β = 0) :
    singularLocallyConstantExtEquiv (TopCat.of M) n (bettiClass E M n β hβ) =
      formExt E M n β hβ := by
  apply Ext.homAddEquiv.injective
  have h := IntegratedSingularDerivedClass.Integration.integratedSingular_derivedClass E M n β hβ
    (bettiClass E M n β hβ) (smoothComparison_bettiClass E M n β hβ)
  change (singularLocallyConstantExtEquiv (TopCat.of M) n (bettiClass E M n β hβ)).hom =
    (formExt E M n β hβ).hom
  refine h.trans ?_
  unfold formExt
  rw [GermResolvedCocycles.cocycleExt_hom]
  rfl

variable [CompactSpace M] [T2Space M]

include E in
/-- Vanishing under the literal closed restriction is sufficient for a
genuine ordinary Betti class to vanish on a neighborhood of the boundary. -/
theorem exists_betti_restrict_neighborhood_zero (D : Set M) (hD : IsClosed D) (n : ℕ)
    (a : Basic.singularCohomology (ModuleCat.of ℂ ℂ) (TopCat.of M) n)
    (ha : (singularLocallyConstantExtEquiv (TopCat.of M) n a).comp
      (Ext.mk₀ (Mumford.ClosedConstantExtension.restriction (X := TopCat.of M) D)) (add_zero n) = 0) :
    ∃ U : Opens M, D ⊆ U ∧ RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℂ ℂ)
      (TopCat.of M) (U : Set M) n a = 0 := by
  let e := singularLocallyConstantExtEquiv (TopCat.of M) n
  obtain ⟨β,hβ,hclass,U,hU,hzero⟩ := exists_supported_form E M D hD n (e a) ha
  have hb : bettiClass E M n β hβ = a := e.injective
    ((singularLocallyConstantExtEquiv_bettiClass E M n β hβ).trans hclass)
  exact ⟨U,hU,hb ▸ bettiClass_restrict_eq_zero E M n β hβ U hzero⟩

#print axioms exists_betti_restrict_neighborhood_zero

end
end Mumford.GermSupportedBettiKernel
