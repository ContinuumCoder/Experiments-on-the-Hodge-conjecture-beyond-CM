import MumfordUpstream.ConstantGermExtensionIso
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution
import OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage

/-! The exact extension-by-zero functor carries the smooth de Rham
resolution to the actual complex of forms with zero boundary germs. -/

namespace Mumford.GermSupportedDeRhamResolution

open OAI CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.GermExtensionByZero
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (D : Set M)

local instance : (extensionFunctor (X := TopCat.of M) D).Additive :=
  extensionFunctor_additive (X := TopCat.of M) D

def ambient :
    ResolutionExactImage.Data (locallyConstantSheaf (TopCat.of M)) where
  complex := SheafDeRham.manifoldDeRhamSheafComplex E M
  augmentation := LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M
  augmentation_d := DeRhamResolution.manifoldLocallyConstantToDeRham_comp_d E M
  isKernel := DeRhamResolution.manifoldLocallyConstantToDeRhamKernelIsLimit E M
  exact_succ := OAI.AlgebraicTopology.DeRham.Comparison.ManifoldSheafPoincare.manifoldDeRhamSheafComplex_exactAt_succ E M

def supported (hD : IsClosed D) :
    ResolutionExactImage.Data
      ((extensionFunctor (X := TopCat.of M) D).obj (locallyConstantSheaf (TopCat.of M))) := by
  let J := extensionFunctor (X := TopCat.of M) D
  let : J.Additive := extensionFunctor_additive (X := TopCat.of M) D
  have hh : ∀ (S : ShortComplex (Sheaves (X := TopCat.of M))), S.Exact → (S.map J).Exact :=
    extension_map_exact (X := TopCat.of M) D hD
  have h := (CategoryTheory.Functor.exact_tfae J |>.out 2 4).1 hh
  let : PreservesFiniteLimits J := h.1
  let : PreservesFiniteColimits J := h.2
  exact ResolutionExactImage.exactImage (ambient E M) J

/-- The supported complex maps to ordinary smooth forms by the literal
kernel inclusions in every degree. -/
def inclusion (hD : IsClosed D) : (supported E M D hD).complex ⟶ (ambient E M).complex :=
  ((extensionInclusion (X := TopCat.of M) D).mapHomologicalComplex (ComplexShape.up ℕ)).app
    (ambient E M).complex

theorem inclusion_normalization (hD : IsClosed D) :
    (supported E M D hD).augmentation ≫ (inclusion E M D hD).f 0 =
      (extensionInclusion (X := TopCat.of M) D).app (locallyConstantSheaf (TopCat.of M)) ≫
        (ambient E M).augmentation :=
  (extensionInclusion (X := TopCat.of M) D).naturality (ambient E M).augmentation

#print axioms supported
#print axioms inclusion_normalization

end
end Mumford.GermSupportedDeRhamResolution
