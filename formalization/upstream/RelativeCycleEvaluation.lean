import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
import OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

/-! A cohomology class supported outside a subspace evaluates to zero
on every actual singular cycle coming from that subspace. -/

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

theorem relativeCohomology_evaluation_subspace {R : Type} [CommRing R]
    (M : ModuleCat R) (X : TopCat) (A : Set X) (n : ℕ)
    (v : (Evaluation.singularScalarChains (R := R) (TopCat.of A)).homology n)
    (α : Basic.singularCohomology M X n)
    (hα : α ∈ LinearMap.range (relativeCohomologyInclusion M X A n).hom) :
    Evaluation.singularEvaluation M X n α
      (singularHomologyPushforward (R := R) (subspaceInclusion X A) n v) = 0 := by
  rw [relativeCohomology_range_inclusion, LinearMap.mem_ker] at hα
  rw [← singularEvaluation_naturality, hα, map_zero]
  rfl

#print axioms relativeCohomology_evaluation_subspace

end

end MumfordUpstream
