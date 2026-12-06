import MumfordUpstream.ChartLevelTangency

/-! A curve in the actual level set certifies the tangency constraint
of a local horizontal lift. -/

namespace Mumford.Cubic

open Set Function Filter
open scoped Topology Manifold

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]

theorem horizontalChartTangent_of_curve
    (c : OpenPartialHomeomorph E M) (Y : Set M) (b : M → ℂ) (b₀ : E →L[ℝ] ℂ)
    (v : E → E) (θ : ℂ) (γ : ℝ → E) (t : ℝ)
    (hc : ContMDiffOn 𝓘(ℝ,E) I 1 c c.source) (ht : γ t ∈ c.source)
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c (γ t))) (hB : ∀ z ∈ c.source, b (c z) = b₀ z)
    (hθ : b₀ (v (γ t)) = θ)
    (hD : HasDerivAt γ (v (γ t)) t) (hY : ∀ᶠ u in 𝓝 t, c (γ u) ∈ Y) :
    chartVectorFieldPushforward (I := I) c v (c (γ t)) ∈ tangentOfVanishingIdeal (I := I) Y (c (γ t)) ∧
      mfderiv I 𝓘(ℝ,ℂ) b (c (γ t)) (chartVectorFieldPushforward c v (c (γ t))) = θ := by
  refine ⟨tangentOfVanishingIdeal_of_curve (c ∘ γ) t _
    (chartVectorFieldPushforward_hasMFDerivAt c v hc γ t ht hD) hY,?_⟩
  unfold chartVectorFieldPushforward
  rw [c.left_inv ht,chart_baseDerivative_pushforward c b b₀ ht
    (((hc _ ht).contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero) hb hB,hθ]

theorem regularChartHorizontalTangent
    (c : OpenPartialHomeomorph E M) (Y : Set M) (b : M → ℂ) (b₀ : E →L[ℝ] ℂ)
    (d : E →L[ℝ] ℂ) (θ : ℂ) (w : E) (hw : d w = 0) (hθ : b₀ w = θ)
    {z : E} (hz : z ∈ c.source) (hZ : c z ∈ Y)
    (hc : ContMDiffOn 𝓘(ℝ,E) I 1 c c.source)
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c z)) (hB : ∀ x ∈ c.source, b (c x) = b₀ x)
    (hY : ∀ x ∈ c.source, c x ∈ Y ↔ d x = 0) :
    chartVectorFieldPushforward (I := I) c (fun _ => w) (c z) ∈ tangentOfVanishingIdeal (I := I) Y (c z) ∧
      mfderiv I 𝓘(ℝ,ℂ) b (c z) (chartVectorFieldPushforward c (fun _ => w) (c z)) = θ := by
  let γ (t : ℝ) := z + t • w
  have h0 : γ 0 = z := by simp [γ]
  have hD (t : ℝ) : HasDerivAt γ w t := by
    simpa only [γ,id_eq,one_smul] using (((hasDerivAt_id t).smul_const w).const_add z)
  have ht : ∀ᶠ u in 𝓝 (0 : ℝ), c (γ u) ∈ Y := by
    have hnh : c.source ∈ 𝓝 (γ 0) := by rw [h0]; exact c.open_source.mem_nhds hz
    have hIn := (hD 0).continuousAt.preimage_mem_nhds hnh
    filter_upwards [hIn] with t ht
    exact (hY (γ t) ht).mpr (by simp [γ,hw,(hY z hz).mp hZ])
  have hh : γ 0 ∈ c.source := h0.symm ▸ hz
  have hB₀ : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c (γ 0)) := by rwa [h0]
  have he := horizontalChartTangent_of_curve c Y b b₀ (fun _ => w) θ γ 0 hc hh hB₀ hB hθ (hD 0) ht
  let T (u : E) : Prop :=
    chartVectorFieldPushforward (I := I) c (fun _ => w) (c u) ∈ tangentOfVanishingIdeal (I := I) Y (c u) ∧
      mfderiv I 𝓘(ℝ,ℂ) b (c u) (chartVectorFieldPushforward c (fun _ => w) (c u)) = θ
  exact Eq.mp (congrArg T h0) (show T (γ 0) from he)

#print axioms horizontalChartTangent_of_curve
#print axioms regularChartHorizontalTangent

end
end Mumford.Cubic
