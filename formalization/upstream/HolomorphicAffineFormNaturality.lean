import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.CoefficientLinearity
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.CochainNaturality

/-! Naturality of the holomorphic realization of an algebraic exterior
form for evaluation diagrams, including actual affine restrictions. -/

namespace MumfordUpstream.HolomorphicAffineFormNaturality

open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {A B E F M N : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  (φ : A →ₐ[ℂ] C(M,ℂ)) (ψ : B →ₐ[ℂ] C(N,ℂ))
  (hφ : ∀ a, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
  (hψ : ∀ a, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ a))
  (cφ : ∀ a, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ (φ a))
  (cψ : ∀ a, ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,ℂ) ∞ (ψ a))
  (r : A →ₐ[ℂ] B) (f : N → M) (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

theorem holomorphicFormMap_naturality (hEval : ∀ a x, ψ (r a) x = φ a (f x))
    (q : ℕ) (w : Algebraic.Forms.Form A q) :
    Holomorphic.Factorization.Smooth.holomorphicFormMap ψ hψ cψ q (Algebraic.Forms.pullback r q w) =
      Holomorphic.HolomorphicPullback.pullback f hf q
        (Holomorphic.Factorization.Smooth.holomorphicFormMap φ hφ cφ q w) := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  exact Smooth.CochainNaturality.smoothFormMap_naturality ψ hψ φ hφ r f
    (Holomorphic.contMDiff_real_of_complex hf) hEval q w

#print axioms holomorphicFormMap_naturality

end
end MumfordUpstream.HolomorphicAffineFormNaturality
