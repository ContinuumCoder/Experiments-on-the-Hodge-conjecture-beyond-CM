import MumfordUpstream.CubicAmbientAnalyticAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The same affine bundle charts are smooth after restricting scalars
to the real numbers. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function
open scoped Manifold ContDiff

noncomputable section

instance compactAmbientRealIsManifold (n : ℕ∞ω) : IsManifold 𝓘(ℝ, AmbientModel) n CompactAmbient := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using
    (ambientAnalyticChart_transition_contDiffOn a b n).restrict_scalars ℝ

theorem ambientRealChart_contMDiffOn (a : AmbientChartIndex) (n : ℕ∞ω) :
    ContMDiffOn 𝓘(ℝ,AmbientModel) 𝓘(ℝ,AmbientModel) n (ambientAnalyticChart a)
      (ambientAnalyticChart a).source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,AmbientModel)) (n := n)
    (mem_range_self a))

theorem ambientRealChart_symm_contMDiff (a : AmbientChartIndex) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ,AmbientModel) 𝓘(ℝ,AmbientModel) n (ambientAnalyticChart a).symm := by
  rw [← contMDiffOn_univ,← ambientAnalyticChart_target a]
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,AmbientModel))
    (n := n) (mem_range_self a))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]

/-- Reindex a projective chart's fibre coordinates while leaving the
complex parameter unchanged. -/
def relativeAmbientRealChart (a : AmbientChartIndex) (l : F ≃L[ℂ] AmbientModel) :
    OpenPartialHomeomorph (ℂ × F) (ℂ × CompactAmbient) :=
  (OpenPartialHomeomorph.refl ℂ).prod
    (l.toHomeomorph.toOpenPartialHomeomorph.trans (ambientAnalyticChart a).symm)

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem relativeAmbientRealChart_apply (a : AmbientChartIndex) (l : F ≃L[ℂ] AmbientModel)
    (z : ℂ × F) :
    relativeAmbientRealChart a l z = (z.1,ambientChartParametrization a (l z.2)) := rfl

theorem relativeAmbientRealChart_contMDiff (a : AmbientChartIndex) (l : F ≃L[ℂ] AmbientModel)
    (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ,ℂ × F) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ,AmbientModel)) n (relativeAmbientRealChart a l) := by
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
  have hL : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,AmbientModel) n (l : F → AmbientModel) :=
    (l.contDiff.restrict_scalars ℝ).contMDiff
  have h := (ambientRealChart_symm_contMDiff a n).comp hL
  exact contMDiff_id.prodMap h

theorem relativeAmbientRealChart_symm_contMDiffOn (a : AmbientChartIndex)
    (l : F ≃L[ℂ] AmbientModel) (n : ℕ∞ω) :
    ContMDiffOn ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ,AmbientModel)) 𝓘(ℝ,ℂ × F) n
      (relativeAmbientRealChart a l).symm (relativeAmbientRealChart a l).target := by
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
  have hL : ContMDiff 𝓘(ℝ,AmbientModel) 𝓘(ℝ,F) n (l.symm : AmbientModel → F) :=
    (l.symm.contDiff.restrict_scalars ℝ).contMDiff
  have h := hL.comp_contMDiffOn (ambientRealChart_contMDiffOn a n)
  apply ((contMDiff_id.contMDiffOn (s := (univ : Set ℂ))).prodMap h).mono
  intro z hz
  refine ⟨mem_univ _,?_⟩
  change z ∈ (relativeAmbientRealChart a l).symm.source at hz
  exact (show z.2 ∈ ((ambientAnalyticChart a).trans l.toHomeomorph.toOpenPartialHomeomorph.symm).source
    from hz.2).1

#print axioms compactAmbientRealIsManifold
#print axioms relativeAmbientRealChart_contMDiff
#print axioms relativeAmbientRealChart_symm_contMDiffOn

end
end MumfordUpstream.CubicAmbientTopology
