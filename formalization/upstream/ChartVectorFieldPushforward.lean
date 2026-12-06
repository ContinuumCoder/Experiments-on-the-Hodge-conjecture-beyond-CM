import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! Transport vector fields and their integral curves from an open
coordinate chart to the ambient manifold. -/

namespace Mumford.Cubic

open Set Function Filter Bundle
open scoped Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The real tangent vector in the ambient manifold obtained by pushing
forward the coordinate vector along the parametrization. -/
def chartVectorFieldPushforward (c : OpenPartialHomeomorph E M) (v : E → E)
    (x : M) : TangentSpace I x :=
  mfderiv 𝓘(ℝ,E) I c (c.symm x) (v (c.symm x))

set_option backward.isDefEq.respectTransparency false in
theorem chartVectorFieldPushforward_contMDiffAt
    (c : OpenPartialHomeomorph E M) (v : E → E) {x : M} (hx : x ∈ c.target)
    (hc : ContMDiffOn 𝓘(ℝ,E) I 2 c c.source)
    (hci : ContMDiffAt I 𝓘(ℝ,E) 1 c.symm x) (hv : ContDiffAt ℝ 1 v (c.symm x)) :
    ContMDiffAt I I.tangent 1 (fun y ↦
      (⟨y,chartVectorFieldPushforward c v y⟩ : TangentBundle I M)) x := by
  let A : TangentBundle 𝓘(ℝ,E) E → TangentBundle I M :=
    tangentMapWithin 𝓘(ℝ,E) I c c.source
  let Q : M → TangentBundle 𝓘(ℝ,E) E := fun y => ⟨c.symm y,v (c.symm y)⟩
  have hA := hc.contMDiffOn_tangentMapWithin
    (m := 1) (by decide) c.open_source.uniqueMDiffOn
  have hQ : ContMDiffAt I (𝓘(ℝ,E)).tangent 1 Q x := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hci,?_⟩
    convert! hv.contMDiffAt.comp x hci with y
    simp [Q]
  have hAQ : ContMDiffAt I I.tangent 1 (A ∘ Q) x := by
    apply ContMDiffAt.comp x _ hQ
    apply (hA _ (c.map_target hx)).contMDiffAt
    exact (c.open_source.preimage (FiberBundle.continuous_proj (F := E)
      (E := TangentSpace 𝓘(ℝ,E) (M := E)))).mem_nhds (c.map_target hx)
  apply hAQ.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hx] with y hy
  change (⟨y,chartVectorFieldPushforward c v y⟩ : TangentBundle I M) =
    ⟨c (c.symm y),mfderivWithin 𝓘(ℝ,E) I c c.source (c.symm y) (v (c.symm y))⟩
  rw [c.right_inv hy, mfderivWithin_of_mem_nhds (c.open_source.mem_nhds (c.map_target hy))]
  rfl

omit [IsManifold I 1 M] in
/-- The ordinary chain rule represents the pushed-forward integral curve
with the intrinsic tangent vector. -/
theorem chartVectorFieldPushforward_hasMFDerivAt
    (c : OpenPartialHomeomorph E M) (v : E → E)
    (hc : ContMDiffOn 𝓘(ℝ,E) I 1 c c.source) (γ : ℝ → E) (t : ℝ) (ht : γ t ∈ c.source)
    (hd : HasDerivAt γ (v (γ t)) t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) I (c ∘ γ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chartVectorFieldPushforward c v (c (γ t)))) := by
  have hcp := ((hc _ ht).contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hγ : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  apply (hcp.hasMFDerivAt.comp t hγ).congr_mfderiv
  unfold chartVectorFieldPushforward
  rw [Function.comp_apply,c.left_inv ht]
  apply ContinuousLinearMap.ext
  intro u
  let r : ℝ := u
  change mfderiv 𝓘(ℝ,E) I c (γ t) (r • v (γ t)) =
    r • mfderiv 𝓘(ℝ,E) I c (γ t) (v (γ t))
  exact map_smul (mfderiv 𝓘(ℝ,E) I c (γ t)) r (v (γ t))

#print axioms chartVectorFieldPushforward_contMDiffAt
#print axioms chartVectorFieldPushforward_hasMFDerivAt

end
end Mumford.Cubic
