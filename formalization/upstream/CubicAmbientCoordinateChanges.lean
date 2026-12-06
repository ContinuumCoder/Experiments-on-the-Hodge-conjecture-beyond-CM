import MumfordUpstream.CubicRealAmbientCharts

/-! Compose a smooth change of relative Euclidean coordinates with a
real affine chart of the compact cubic ambient space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function
open scoped Manifold ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem relativeAmbientRealChart_change_contMDiffOn (a : AmbientChartIndex)
    (l : F ≃L[ℂ] AmbientModel) (c : OpenPartialHomeomorph E (ℂ × F)) (n : ℕ∞ω)
    (h : ContDiffOn ℝ n (c : E → ℂ × F) c.source) :
    ContMDiffOn 𝓘(ℝ,E) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ,AmbientModel)) n
      (c.trans (relativeAmbientRealChart a l)) (c.trans (relativeAmbientRealChart a l)).source :=
  (relativeAmbientRealChart_contMDiff a l n).comp_contMDiffOn
    (h.contMDiffOn.mono (fun _ hx => hx.1))

theorem relativeAmbientRealChart_change_symm_contMDiffOn (a : AmbientChartIndex)
    (l : F ≃L[ℂ] AmbientModel) (c : OpenPartialHomeomorph E (ℂ × F)) (n : ℕ∞ω)
    (h : ContDiffOn ℝ n (c.symm : ℂ × F → E) c.target) :
    ContMDiffOn ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ,AmbientModel)) 𝓘(ℝ,E) n
      (c.trans (relativeAmbientRealChart a l)).symm (c.trans (relativeAmbientRealChart a l)).target :=
  h.contMDiffOn.comp ((relativeAmbientRealChart_symm_contMDiffOn a l n).mono (fun _ hx => hx.1))
    (fun _ hx => hx.2)

theorem relativeAmbientRealChart_source (a : AmbientChartIndex) (l : F ≃L[ℂ] AmbientModel) :
    (relativeAmbientRealChart a l).source = univ := by
  ext z
  constructor
  · exact fun _ => mem_univ _
  · intro _
    change z ∈ (OpenPartialHomeomorph.refl ℂ).source ×ˢ
      (l.toHomeomorph.toOpenPartialHomeomorph.trans (ambientAnalyticChart a).symm).source
    refine ⟨mem_univ _,mem_univ _,?_⟩
    simp [ambientAnalyticChart_target]

#print axioms relativeAmbientRealChart_change_contMDiffOn
#print axioms relativeAmbientRealChart_change_symm_contMDiffOn

end
end MumfordUpstream.CubicAmbientTopology
