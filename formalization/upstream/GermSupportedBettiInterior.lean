import MumfordUpstream.GermSupportedBettiKernel
import MumfordUpstream.ComplexInteriorNeighborhood

/-! The literal closed restriction kernel maps into the complexified
image of rational compact-support extension on a compact manifold. -/

namespace Mumford.GermSupportedBettiInterior

open OAI CategoryTheory CategoryTheory.Abelian Topology TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.SingularExtNaturality
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.CompactInteriorOrthogonality
open scoped _root_.Manifold ContDiff TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [StronglyLocallyContractibleSpace M] [MetrizableSpace M] [CompactSpace M] [T2Space M]

local instance : HasDerivedCategory.{1} (ComplexSheaves (TopCat.of M)) :=
  HasDerivedCategory.standard _
local instance : HasExt.{1} (ComplexSheaves (TopCat.of M)) := hasExt_of_hasDerivedCategory _

include E in
/-- Closed restriction is the actual coefficient sheaf map to the closed
complement. The lift is in the tensor of the rational compact-support group. -/
theorem mem_baseChange_interiorExtension_of_closedRestriction_zero (U : Opens M) (n : ℕ)
    (x : ℂ ⊗[ℚ] Basic.singularCohomology (ModuleCat.of ℚ ℚ) (TopCat.of M) n)
    (hx : (singularLocallyConstantExtEquiv (TopCat.of M) n
        (singularCohomologyComplexification (TopCat.of M) n x)).comp
      (Ext.mk₀ (ClosedConstantExtension.restriction (X := TopCat.of M) (U : Set M)ᶜ)) (add_zero n) = 0) :
    x ∈ ((interiorExtension U n).hom.baseChange ℂ).range := by
  obtain ⟨N,hN,hzero⟩ := GermSupportedBettiKernel.exists_betti_restrict_neighborhood_zero
    E M (U : Set M)ᶜ U.isOpen.isClosed_compl n (singularCohomologyComplexification (TopCat.of M) n x) hx
  exact MumfordUpstream.ComplexInteriorNeighborhood.mem_baseChange_interiorExtension_of_neighborhood_zero
    U N hN n x hzero

#print axioms mem_baseChange_interiorExtension_of_closedRestriction_zero

end
end Mumford.GermSupportedBettiInterior
