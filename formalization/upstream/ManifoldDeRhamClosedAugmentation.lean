import MumfordUpstream.ManifoldDeRhamClosedRestriction
import OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization

/-! Actual smooth pullback to a closed stratum preserves the degree-zero
augmentation by the literal locally constant restriction. -/

namespace Mumford.ManifoldDeRhamClosedAugmentation

open OAI CategoryTheory Opposite TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.ManifoldDeRhamClosedRestriction
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

variable (g : M → N) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g)

private abbrev topMap : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨g,hg.continuous⟩

theorem augmentation_natural :
    LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf F N ≫
      (deRhamSheafDirectImage g hg).f 0 =
    ConstantPullbackNormalization.locallyConstantDirectImage (topMap g hg) ≫
      (sheafDirectImage (topMap g hg)).map (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let V := (Opens.map (topMap g hg)).obj U.unop
  let h := (SingularPresheafPullback.openPreimageMap (topMap g hg) U.unop).hom
  change openPullback g hg U.unop 0 (LocallyConstant.locallyConstantToManifoldZeroForm F U.unop f) =
    LocallyConstant.locallyConstantToManifoldZeroForm E V
      (LocallyConstant.comapₗ ℂ h f)
  apply Open.SmoothOpenManifoldForm.ext
  intro x
  rw [openPullback_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    LocallyConstant.locallyConstantToManifoldZeroForm_apply,
    LocallyConstant.locallyConstantToManifoldZeroForm_apply]
  rfl

#print axioms augmentation_natural

end
end Mumford.ManifoldDeRhamClosedAugmentation
