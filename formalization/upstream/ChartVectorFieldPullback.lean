import MumfordUpstream.ChartVectorFieldPushforward
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Reading a smooth manifold vector field in any smooth local
coordinate chart preserves the regularity needed for its ODE. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function
open scoped Manifold Topology ContDiff

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

def chartVectorFieldPullback (c : OpenPartialHomeomorph M E)
    (v : (x : M) → TangentSpace I x) (z : E) : E :=
  mfderiv I 𝓘(ℝ,E) c (c.symm z) (v (c.symm z))

theorem chartVectorFieldPullback_contDiffAt
    (c : OpenPartialHomeomorph M E) (v : (x : M) → TangentSpace I x)
    {z : E} (hz : z ∈ c.target)
    (hc : ContMDiffOn I 𝓘(ℝ,E) 2 c c.source)
    (hci : ContMDiffAt 𝓘(ℝ,E) I 1 c.symm z)
    (hv : ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) (c.symm z)) :
    ContDiffAt ℝ 1 (chartVectorFieldPullback c v) z := by
  let A := tangentMapWithin I 𝓘(ℝ,E) c c.source
  let Q : E → TangentBundle I M := fun y => ⟨c.symm y,v (c.symm y)⟩
  have hQ : ContMDiffAt 𝓘(ℝ,E) I.tangent 1 Q z := hv.comp z hci
  have hA := hc.contMDiffOn_tangentMapWithin (m := 1) (by decide) c.open_source.uniqueMDiffOn
  have hAQ : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (A ∘ Q) z := by
    apply ContMDiffAt.comp z _ hQ
    apply (hA _ (c.map_target hz)).contMDiffAt
    exact (c.open_source.preimage (FiberBundle.continuous_proj (F := F)
      (E := TangentSpace I (M := M)))).mem_nhds (c.map_target hz)
  have hReg := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ,E)).contMDiffAt.comp z hAQ
  apply ContMDiffAt.contDiffAt
  apply hReg.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hz] with w hw
  change mfderiv I 𝓘(ℝ,E) c (c.symm w) (v (c.symm w)) =
    mfderivWithin I 𝓘(ℝ,E) c c.source (c.symm w) (v (c.symm w))
  rw [mfderivWithin_of_mem_nhds (c.open_source.mem_nhds (c.map_target hw))]

theorem chartVectorFieldPullback_hasDerivAt
    (c : OpenPartialHomeomorph M E) (v : (x : M) → TangentSpace I x)
    (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ c.source)
    (hc : MDifferentiableAt I 𝓘(ℝ,E) c (γ t))
    (hD : HasMFDerivAt 𝓘(ℝ,ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) :
    HasDerivAt (c ∘ γ) (chartVectorFieldPullback c v (c (γ t))) t := by
  let D : ℝ →L[ℝ] E := mfderiv I 𝓘(ℝ,E) c (γ t) ∘L ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)))
  have h : HasFDerivAt (c ∘ γ) D t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hc.hasMFDerivAt.comp t hD)
  have h₁ : HasDerivAt (c ∘ γ) (D 1) t := h.hasDerivAt
  apply h₁.congr_deriv
  change mfderiv I 𝓘(ℝ,E) c (γ t) (((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) 1) =
    mfderiv I 𝓘(ℝ,E) c (c.symm (c (γ t))) (v (c.symm (c (γ t))))
  rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,c.left_inv ht]

#print axioms chartVectorFieldPullback_contDiffAt
#print axioms chartVectorFieldPullback_hasDerivAt

end
end MumfordUpstream.RelativeBoundaryCoordinates
