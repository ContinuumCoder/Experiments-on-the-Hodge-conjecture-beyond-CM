import MumfordUpstream.HolomorphicMeridianComparison
import MumfordUpstream.LogarithmicAlgebraicRealization

/-! The normalized holomorphic meridian of an actual complement
has the ordinary relative Thom boundary in the same orientation. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem holomorphicMeridianPullback_relative_boundary
    (h : TopCat.of X ⟶ TopCat.of ℂ) (U : Opens X)
    (hU : Set.MapsTo h (U : Set X) ({0}ᶜ : Set ℂ))
    (hSmooth : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (logarithmicEquationRestriction h U hU)) :
    ∃ a : ManifoldDeRham.manifoldClosedForms E U 1,
      a.val = Holomorphic.DeRhamComplex.inclusion E U 1
        (Holomorphic.HolomorphicPullback.pullback (logarithmicEquationRestriction h U hU) hSmooth
          1 normalizedHolomorphicMeridian) ∧
      RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ)
        (TopCat.of X) (U : Set X) 1 (smoothClosedFormBettiClass (E := E) (X := ↥U) 1 a) =
      rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
        ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) h hU 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) := by
  let f := logarithmicEquationRestriction h U hU
  let hs := Holomorphic.contMDiff_real_of_complex hSmooth
  let form := ClosedPullback.manifoldClosedFormsPullback f hs 1 normalizedLogarithmicForm
  refine ⟨form,?_,?_⟩
  · rw [Holomorphic.HolomorphicPullback.pullback_inclusion,normalizedHolomorphicMeridian_inclusion]
    rfl
  · obtain ⟨a,ha,hB⟩ := normalizedLogarithmicEquation_has_Thom_boundary h U hU hs
    let δ := RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ)
      (TopCat.of X) (U : Set X) 1
    let c := rationalToComplexRelativeCohomology (TopCat.of X) (U : Set X) 2
    exact (congrArg δ ha.symm).trans
      ((rationalToComplexRelativeCohomology_connecting (TopCat.of X) (U : Set X) 1 a).symm.trans
        (congrArg c hB))

#print axioms holomorphicMeridianPullback_relative_boundary

end
end MumfordUpstream.LogarithmicMeridian
