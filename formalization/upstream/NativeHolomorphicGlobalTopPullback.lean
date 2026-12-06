import MumfordUpstream.NativeHolomorphicSheafPullback
import MumfordUpstream.CanonicalHolomorphicBettiRealization

/-! The global holomorphic section associated to a form commutes
with ordinary holomorphic pullback. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MetrizableSpace M] [MetrizableSpace N]
  [StronglyLocallyContractibleSpace M] [StronglyLocallyContractibleSpace N]
  (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

theorem holomorphicSheafDirectPullback_top (q : ℕ) (a : (Holomorphic.DeRhamComplex.complex F N).X q) :
    ((holomorphicSheafDirectPullback f hf).f q).hom.app (op ⊤)
        ((holomorphicSheafSections (TopCat.of N) F).f q a) =
      (holomorphicSheafSections (TopCat.of M) E).f q
        ((Holomorphic.HolomorphicPullback.pullbackCochainMap f hf).f q a) := by
  rw [holomorphicSheafSections_f_apply,holomorphicSheafSections_f_apply,holomorphicSheafDirectPullback_app]
  congr 1
  change _ = Holomorphic.HolomorphicPullback.pullback (Subtype.val : (⊤ : Opens M) → M)
    contMDiff_subtype_val q (Holomorphic.HolomorphicPullback.pullback f hf q a)
  rw [← Holomorphic.HolomorphicPullback.pullback_comp,← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

#print axioms holomorphicSheafDirectPullback_top

end
end MumfordUpstream.NativeHolomorphicSheafPullback
