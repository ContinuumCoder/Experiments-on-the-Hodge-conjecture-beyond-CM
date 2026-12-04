import MumfordUpstream.CubicAffinePoleSheaf
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Holomorphic pullback from the ambient complement to its affine charts -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

theorem ambientChartParametrization_contMDiff (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (ambientChartParametrization a) := by
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a, rfl⟩
  have h := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)
  rwa [ambientAnalyticChart_target, contMDiffOn_univ, show ((ambientAnalyticChart a).symm : AmbientModel → CompactAmbient) =
    ambientChartParametrization a from funext (ambientAnalyticChart_symm_apply a)] at h

def chartPreimageOpen (a : AmbientChartIndex) (W : Opens CompactAmbient) : Opens AmbientModel :=
  ⟨ambientChartParametrization a ⁻¹' (W : Set CompactAmbient),
    W.isOpen.preimage (ambientChartParametrization_isOpenEmbedding a).continuous⟩

def chartParametrizationOnComplement (a : AmbientChartIndex) (W : Opens CompactAmbient)
    (V : Opens AmbientModel) (hV : V ≤ chartPreimageOpen a W) :
    (↥(V ⊓ affineComplement a)) → ↥(W ⊓ ambientComplement) := fun x =>
  ⟨ambientChartParametrization a x.val, hV x.property.1,
    (show x.val ∈ (ambientChartParametrization a) ⁻¹' (ambientComplement : Set ambientTop) by
      rw [← affineComplement_preimage]; exact x.property.2)⟩

theorem chartParametrizationOnComplement_contMDiff (a : AmbientChartIndex) (W : Opens CompactAmbient)
    (V : Opens AmbientModel) (hV : V ≤ chartPreimageOpen a W) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (chartParametrizationOnComplement a W V hV) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientChartParametrization_contMDiff a).comp contMDiff_subtype_val

abbrev HolomorphicFormsOnAmbientComplementOpen (W : Opens CompactAmbient) (p : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel (↥(W ⊓ ambientComplement)) p

/-- Pullback to the model coordinates on a specified open in the complement. -/
def ambientPoleChartPullback (a : AmbientChartIndex) (p : ℕ) (W : Opens CompactAmbient)
    (V : Opens AmbientModel) (hV : V ≤ chartPreimageOpen a W) :
    HolomorphicFormsOnAmbientComplementOpen W p →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ affineComplement a)) p :=
  Holomorphic.HolomorphicPullback.pullback (chartParametrizationOnComplement a W V hV)
    (chartParametrizationOnComplement_contMDiff a W V hV) p

theorem ambientPoleChartPullback_differential (a : AmbientChartIndex) (p : ℕ) (W : Opens CompactAmbient)
    (V : Opens AmbientModel) (hV : V ≤ chartPreimageOpen a W) (form : HolomorphicFormsOnAmbientComplementOpen W p) :
    Holomorphic.DeRhamComplex.differential AmbientModel (↥(V ⊓ affineComplement a)) p
      (ambientPoleChartPullback a p W V hV form) =
      ambientPoleChartPullback a (p + 1) W V hV
        (Holomorphic.DeRhamComplex.differential AmbientModel (↥(W ⊓ ambientComplement)) p form) :=
  Holomorphic.HolomorphicPullback.pullback_differential _ _ p form

abbrev holomorphicOpenRestriction {X : Type} [TopologicalSpace X] [ChartedSpace AmbientModel X]
    [IsManifold 𝓘(ℂ, AmbientModel) ∞ X] {U V : Opens X} (h : U ≤ V) (p : ℕ) :
    Holomorphic.DeRhamComplex.forms AmbientModel V p →ₗ[ℂ] Holomorphic.DeRhamComplex.forms AmbientModel U p :=
  Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h) (contMDiff_inclusion h) p

/-- Pullback to a chart commutes with restriction of the ambient open and of the chart open. -/
theorem ambientPoleChartPullback_restrict (a : AmbientChartIndex) (p : ℕ) {W W' : Opens CompactAmbient}
    {V V' : Opens AmbientModel} (hW : W' ≤ W) (hV : V' ≤ V) (hVW : V ≤ chartPreimageOpen a W)
    (hVW' : V' ≤ chartPreimageOpen a W') (form : HolomorphicFormsOnAmbientComplementOpen W p) :
    ambientPoleChartPullback a p W' V' hVW' (holomorphicOpenRestriction (inf_le_inf_right ambientComplement hW) p form) =
      holomorphicOpenRestriction (inf_le_inf_right (affineComplement a) hV) p
        (ambientPoleChartPullback a p W V hVW form) := by
  unfold ambientPoleChartPullback holomorphicOpenRestriction
  rw [← Holomorphic.HolomorphicPullback.pullback_comp, ← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

theorem ambientPoleChartPullback_restrictChart (a : AmbientChartIndex) (p : ℕ) (W : Opens CompactAmbient)
    {V V' : Opens AmbientModel} (hV : V' ≤ V) (hVW : V ≤ chartPreimageOpen a W)
    (form : HolomorphicFormsOnAmbientComplementOpen W p) :
    ambientPoleChartPullback a p W V' (hV.trans hVW) form =
      holomorphicOpenRestriction (inf_le_inf_right (affineComplement a) hV) p
        (ambientPoleChartPullback a p W V hVW form) := by
  unfold ambientPoleChartPullback holomorphicOpenRestriction
  rw [← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

#print axioms ambientChartParametrization_contMDiff
#print axioms ambientPoleChartPullback_restrict

end

end MumfordUpstream.CubicAmbientTopology
