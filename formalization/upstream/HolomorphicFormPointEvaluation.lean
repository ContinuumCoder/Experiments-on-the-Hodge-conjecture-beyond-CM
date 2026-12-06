import OAI.AlgebraicGeometry.Comparison.Betti.ManifoldHolomorphicModules

/-! Point evaluation of ordinary holomorphic forms is additive, and
scalars act by evaluation of their holomorphic coefficient. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

def holomorphicFormPointEvaluation (n : ℕ) (x : M) (v : Fin n → TangentSpace 𝓘(ℝ,E) x) :
    DeRhamComplex.forms E M n →+ ℂ where
  toFun a := DeRhamComplex.inclusion E M n a x v
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

theorem holomorphicFormPointEvaluation_smul (n : ℕ) (x : M) (v : Fin n → TangentSpace 𝓘(ℝ,E) x)
    (f : C^∞⟮𝓘(ℂ,E), M; 𝓘(ℂ), ℂ⟯) (a : DeRhamComplex.forms E M n) :
    holomorphicFormPointEvaluation n x v (f • a) = f x * holomorphicFormPointEvaluation n x v a := by
  have h := ManifoldHolomorphicModules.manifoldFormsFunctionModule_apply n f a x
  exact congrArg (· v) h

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

theorem holomorphicFormPointEvaluation_pullback (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (n : ℕ) (x : M) (v : Fin n → TangentSpace 𝓘(ℝ,E) x) (a : DeRhamComplex.forms F N n) :
    holomorphicFormPointEvaluation n x v (HolomorphicPullback.pullback g hg n a) =
      holomorphicFormPointEvaluation n (g x) (fun i => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (v i)) a := by
  change DeRhamComplex.inclusion E M n (HolomorphicPullback.pullback g hg n a) x v = _
  rw [HolomorphicPullback.pullback_inclusion]
  rfl

#print axioms holomorphicFormPointEvaluation_smul
#print axioms holomorphicFormPointEvaluation_pullback

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
