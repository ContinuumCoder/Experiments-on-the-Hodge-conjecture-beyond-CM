import MumfordUpstream.ChartVectorFieldPushforward

/-! Coordinates for tangent vectors on the ambient manifold, with
the chain-rule identities on the domain of a smooth chart. -/

namespace Mumford.Cubic

open Set Function Filter Bundle
open scoped Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A tangent field read in the coordinates of a local parametrization. -/
def chartVelocityPullback (c : OpenPartialHomeomorph E M)
    (v : (x : M) → TangentSpace I x) (z : E) : E :=
  mfderiv I 𝓘(ℝ,E) c.symm (c z) (v (c z))

theorem chartVelocityPullback_contDiffAt
    (c : OpenPartialHomeomorph E M) (v : (x : M) → TangentSpace I x)
    {z : E} (hz : z ∈ c.source)
    (hc : ContMDiffAt 𝓘(ℝ,E) I 1 c z)
    (hci : ContMDiffOn I 𝓘(ℝ,E) 2 c.symm c.target)
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)) (c z)) :
    ContDiffAt ℝ 1 (chartVelocityPullback c v) z := by
  let Q (x : E) : TangentBundle I M := ⟨c x,v (c x)⟩
  let A := tangentMapWithin I 𝓘(ℝ,E) c.symm c.target
  have hQ : ContMDiffAt 𝓘(ℝ,E) I.tangent 1 Q z := hv.comp z hc
  have hA := hci.contMDiffOn_tangentMapWithin (m := 1) (by decide) c.open_target.uniqueMDiffOn
  have hm : Q z ∈ π F (TangentSpace I) ⁻¹' c.target := c.map_source hz
  have hopen : IsOpen (π F (TangentSpace I) ⁻¹' c.target) :=
    c.open_target.preimage (FiberBundle.continuous_proj _ _)
  have hAQ := ((hA _ hm).contMDiffAt (hopen.mem_nhds hm)).comp z hQ
  have hComp := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ,E) (n := 1)).contMDiffAt.comp z hAQ
  apply hComp.contDiffAt.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hz] with y hy
  change chartVelocityPullback c v y = mfderivWithin I 𝓘(ℝ,E) c.symm c.target (c y) (v (c y))
  rw [mfderivWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hy))]
  rfl

omit [IsManifold I 1 M] in
/-- Pushing the coordinate field forward recovers the original vector
at every point in the chart. -/
theorem chartVelocityPullback_pushforward
    (c : OpenPartialHomeomorph E M) (v : (x : M) → TangentSpace I x)
    {x : M} (hx : x ∈ c.target)
    (hc : MDifferentiableAt 𝓘(ℝ,E) I c (c.symm x)) (hi : MDifferentiableAt I 𝓘(ℝ,E) c.symm x) :
    chartVectorFieldPushforward c (chartVelocityPullback c v) x = v x := by
  have heq : (c : E → M) ∘ c.symm =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    exact c.right_inv hy
  have hEqx : (c : E → M) (c.symm x) = x := c.right_inv hx
  have hP := ((hasMFDerivAt_id (I := I) (x := x)).congr_of_eventuallyEq heq).mfderiv
  rw [mfderiv_comp _ hc hi] at hP
  unfold chartVectorFieldPushforward chartVelocityPullback
  have hEval := congrArg (fun f => f (v x)) hP
  rw [hEqx] at hEval ⊢
  exact hEval

#print axioms chartVelocityPullback_contDiffAt
#print axioms chartVelocityPullback_pushforward

end
end Mumford.Cubic
