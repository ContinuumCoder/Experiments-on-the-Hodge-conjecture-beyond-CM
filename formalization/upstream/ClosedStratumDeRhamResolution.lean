import MumfordUpstream.ClosedPushforwardStalk
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! Closed-stratum columns use the actual direct images of the smooth
de Rham resolutions of the strata. -/

namespace Mumford.ClosedStratumDeRhamResolution

open OAI CategoryTheory Topology
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution
open scoped _root_.Manifold ContDiff

noncomputable section

variable {X : TopCat.{0}} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local instance (i : TopCat.of M ⟶ X) :
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) i).Additive := ⟨rfl⟩

def augmentation (i : TopCat.of M ⟶ X) :=
  ((TopCat.Sheaf.pushforward (ModuleCat ℂ) i).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (manifoldLocallyConstantDeRhamAugmentation E M)

/-- The actual pushed-forward de Rham column resolves the closed direct
image of the locally constant coefficients. -/
theorem augmentation_quasiIso (i : TopCat.of M ⟶ X) (hi : IsClosedEmbedding i) :
    QuasiIso (augmentation (E := E) i) := by
  exact @Mumford.ClosedPushforwardStalk.map_quasiIso ℂ _ _ _ i hi _ _
    (manifoldLocallyConstantDeRhamAugmentation E M)
    (manifoldLocallyConstantDeRhamAugmentation_quasiIso E M)

#print axioms augmentation_quasiIso

end
end Mumford.ClosedStratumDeRhamResolution
