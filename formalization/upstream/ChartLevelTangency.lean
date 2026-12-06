import MumfordUpstream.ChartVelocityPullback
import MumfordUpstream.VanishingIdealTangentSpace

/-! Linear equations in a smooth chart translate the intrinsic
vanishing-ideal and horizontal constraints into coordinate velocities. -/

namespace Mumford.Cubic

open Function Set Filter
open scoped Topology Manifold

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [IsManifold I 1 M] in
theorem chartLevel_normalVelocity
    (c : OpenPartialHomeomorph E M) (d : E →L[ℝ] ℂ)
    (Y : Set M) (v : (x : M) → TangentSpace I x) {z : E} (hz : z ∈ c.source)
    (hi : MDifferentiableAt I 𝓘(ℝ,E) c.symm (c z))
    (hd : ∀ x ∈ c.target, x ∈ Y → d (c.symm x) = 0)
    (hv : v (c z) ∈ tangentOfVanishingIdeal Y (c z)) :
    d (chartVelocityPullback c v z) = 0 := by
  have hD : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) d (c.symm (c z)) d :=
    hasMFDerivAt_iff_hasFDerivAt.mpr d.hasFDerivAt
  let f := d ∘ c.symm
  have hf := hD.comp (c z) hi.hasMFDerivAt
  have hNear : ∀ᶠ x in 𝓝[Y] (c z), f x = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hz)),
      self_mem_nhdsWithin] with x hx hY
    exact hd x hx hY
  have h := tangentOfVanishingIdeal_apply hv f hf.mdifferentiableAt hNear
  rw [hf.mfderiv] at h
  exact h

omit [IsManifold I 1 M] in
theorem chart_baseDerivative_pushforward
    (c : OpenPartialHomeomorph E M) (b : M → ℂ) (b₀ : E →L[ℝ] ℂ)
    {z : E} (hz : z ∈ c.source) (hc : MDifferentiableAt 𝓘(ℝ,E) I c z)
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c z))
    (he : ∀ w ∈ c.source, b (c w) = b₀ w) (w : E) :
    mfderiv I 𝓘(ℝ,ℂ) b (c z) (mfderiv 𝓘(ℝ,E) I c z w) = b₀ w := by
  have h : (b ∘ c) =ᶠ[𝓝 z] (b₀ : E → ℂ) := by
    filter_upwards [c.open_source.mem_nhds hz] with y hy
    exact he y hy
  have hD : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) b₀ z b₀ :=
    hasMFDerivAt_iff_hasFDerivAt.mpr b₀.hasFDerivAt
  have hd := (hD.congr_of_eventuallyEq h).mfderiv
  rw [mfderiv_comp _ hb hc] at hd
  have hh := congrArg (fun u : E →L[ℝ] ℂ => u w) hd
  change mfderiv I 𝓘(ℝ,ℂ) b (c z) (mfderiv 𝓘(ℝ,E) I c z w) =
    tangentSpaceCast 𝓘(ℝ,ℂ) (b₀ z) ((b ∘ c) z) (b₀ w) at hh
  have heq : (b ∘ c) z = b₀ z := he z hz
  rw [heq] at hh
  exact hh

omit [IsManifold I 1 M] in
theorem chart_baseDerivative_pullback
    (c : OpenPartialHomeomorph E M) (b : M → ℂ) (b₀ : E →L[ℝ] ℂ)
    (v : (x : M) → TangentSpace I x) {z : E} (hz : z ∈ c.source)
    (hc : MDifferentiableAt 𝓘(ℝ,E) I c z)
    (hi : MDifferentiableAt I 𝓘(ℝ,E) c.symm (c z))
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c z))
    (he : ∀ w ∈ c.source, b (c w) = b₀ w) :
    b₀ (chartVelocityPullback c v z) = mfderiv I 𝓘(ℝ,ℂ) b (c z) (v (c z)) := by
  have hp := chartVelocityPullback_pushforward c v (c.map_source hz)
    (by rw [c.left_inv hz]; exact hc) hi
  unfold chartVectorFieldPushforward at hp
  rw [c.left_inv hz] at hp
  rw [← hp]
  exact (chart_baseDerivative_pushforward c b b₀ hz hc hb he _).symm

#print axioms chartLevel_normalVelocity
#print axioms chart_baseDerivative_pushforward
#print axioms chart_baseDerivative_pullback

end
end Mumford.Cubic
