import MumfordUpstream.ChartVectorFieldPullback
import MumfordUpstream.VanishingIdealTangentSpace
import MumfordUpstream.NormalCoordinateInvariance

/-! At a contact with a smooth boundary, tangency prevents a smooth
integral curve from crossing the boundary in either time direction. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Mumford.Cubic
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]

theorem eventually_mem_boundary_of_integralCurve
    (c : OpenPartialHomeomorph M E) (d : E →L[ℝ] ℂ) (j : ℂ →L[ℝ] E)
    (hJ : ∀ z, d (j z) = z) (Y : Set M) (v : (y : M) → TangentSpace I y)
    (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ c.source) (htY : γ t ∈ Y)
    (hC : ContMDiffAt I 𝓘(ℝ,E) 2 c (γ t))
    (hCi : ContMDiffAt 𝓘(ℝ,E) I 1 c.symm (c (γ t)))
    (hV : ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) (γ t))
    (hEq : ∀ᶠ y in 𝓝 (γ t), y ∈ Y ↔ d (c y) = 0)
    (hTan : ∀ᶠ y in 𝓝 (γ t), y ∈ Y → v y ∈ tangentOfVanishingIdeal (I := I) Y y)
    (hD : ∀ᶠ u in 𝓝 t, HasMFDerivAt 𝓘(ℝ,ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u)))) :
    ∀ᶠ u in 𝓝 t, γ u ∈ Y := by
  let x := γ t
  have hTγ : Tendsto γ (𝓝 t) (𝓝 x) := hD.self_of_nhds.1
  have hxN : d (c x) = 0 := hEq.self_of_nhds.mp htY
  obtain ⟨S,hS,hReg⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by decide)).mp hC
  have hOpen : {y | y ∈ c.source ∧ y ∈ S ∧ (y ∈ Y ↔ d (c y) = 0) ∧
      (y ∈ Y → v y ∈ tangentOfVanishingIdeal (I := I) Y y)} ∈ 𝓝 x :=
    Filter.Eventually.and (c.open_source.mem_nhds ht) (Filter.Eventually.and hS (hEq.and hTan))
  obtain ⟨U,hU,hUo,hxU⟩ := mem_nhds_iff.mp hOpen
  let e := c.restrOpen U hUo
  have hxE : x ∈ e.source := ⟨ht,hxU⟩
  have heSmooth : ContMDiffOn I 𝓘(ℝ,E) 2 e e.source := hReg.mono (fun _ hy => (hU hy.2).2.1)
  have heI : ContMDiffAt 𝓘(ℝ,E) I 1 e.symm (e x) := hCi
  have heV : ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) (e.symm (e x)) := by
    rw [e.left_inv hxE]
    exact hV
  let w := chartVectorFieldPullback e v
  have hW := chartVectorFieldPullback_contDiffAt e v (e.map_source hxE) heSmooth heI heV
  obtain ⟨L,T,hT,hL⟩ := hW.exists_lipschitzOnWith
  have hZero (z : E) (hz : z ∈ e.target) (hz₀ : d z = 0) : d (w z) = 0 := by
    let y := e.symm z
    have hy : y ∈ e.source := e.map_target hz
    have heq : e y = z := e.right_inv hz
    have hyY : y ∈ Y := (hU hy.2).2.2.1.mpr (show d (e y) = 0 by rwa [heq])
    have hVan : ∀ᶠ y' in 𝓝[Y] y, (d ∘ e) y' = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hy.2),self_mem_nhdsWithin]
        with y' hy'U hy'Y
      exact (hU hy'U).2.2.1.mp hy'Y
    have hce := ((heSmooth y hy).contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    have hd := d.contMDiff.mdifferentiableAt (x := e y) (by decide : (ω : ℕ∞ω) ≠ 0)
    have hTanY := (hU hy.2).2.2.2 hyY
    have h := tangentOfVanishingIdeal_apply hTanY (d ∘ e) (hd.comp y hce) hVan
    rw [mfderiv_comp y hd hce, mfderiv_eq_fderiv, d.hasFDerivAt.fderiv] at h
    exact h
  have hWt : ∀ᶠ z in 𝓝 (e x), ‖d (w z)‖ ≤ (‖d‖ * (L : ℝ) * ‖j‖) * ‖d z‖ :=
    eventually_linearLevel_norm_le d j hJ hxN (inter_mem hT (e.open_target.mem_nhds (e.map_source hxE)))
      (hL.mono inter_subset_left) (fun z hz hz₀ => hZero z hz.2 hz₀)
  have hFlow : Tendsto (e ∘ γ) (𝓝 t) (𝓝 (e x)) := (e.continuousAt hxE).tendsto.comp hTγ
  have hD' : ∀ᶠ u in 𝓝 t, HasDerivAt (d ∘ e ∘ γ) (d (w (e (γ u)))) u := by
    filter_upwards [hD,hTγ.eventually (e.open_source.mem_nhds hxE)] with u hu huE
    have heD := ((heSmooth _ huE).contMDiffAt (e.open_source.mem_nhds huE)).mdifferentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    exact d.hasFDerivAt.comp_hasDerivAt u (chartVectorFieldPullback_hasDerivAt e v γ u huE heD hu)
  have hZero' := eventually_zero_of_norm_deriv_le (u' := fun u => d (w (e (γ u)))) hxN hD'
    (hFlow.eventually hWt)
  filter_upwards [hZero',hTγ.eventually hEq] with u hu huY
  exact huY.mpr hu

#print axioms eventually_mem_boundary_of_integralCurve

end
end MumfordUpstream.RelativeBoundaryCoordinates
