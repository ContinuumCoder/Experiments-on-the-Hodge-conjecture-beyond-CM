import MumfordUpstream.NormalCrossingIntegralCurves
import MumfordUpstream.NormalCrossingBranchDensity

/-! A smooth field tangent to an unlabelled normal-crossing divisor preserves its support. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Mumford.Cubic
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {F H M K J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype J] [DecidableEq J]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]

private abbrev E (J K : Type*) := ℂ × ((J → ℂ) × K)

private def coord (i : J) : E J K →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) i).comp
    ((ContinuousLinearMap.fst ℝ (J → ℂ) K).comp (ContinuousLinearMap.snd ℝ ℂ ((J → ℂ) × K)))

private def insert (i : J) : ℂ →L[ℝ] E J K :=
  (0 : ℂ →L[ℝ] ℂ).prod
    ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : J => ℂ) i).prod (0 : ℂ →L[ℝ] K))

private theorem coord_insert (i : J) (z : ℂ) : coord (K := K) i (insert (K := K) i z) = z := by
  simp [coord,insert]

/-- A flow preserving the local vanishing ideal of the union preserves the union itself.
The branches need only be labelled in a neighborhood of the contact point. -/
theorem eventually_mem_unlabelledBoundary_of_integralCurve
    (c : OpenPartialHomeomorph M (E J K)) (Y : Set M) (v : (y : M) → TangentSpace I y)
    (γ : ℝ → M) (t : ℝ) (ht : γ t ∈ c.source) (htY : γ t ∈ Y)
    (hC : ContMDiffAt I 𝓘(ℝ,E J K) 2 c (γ t))
    (hCi : ContMDiffAt 𝓘(ℝ,E J K) I 1 c.symm (c (γ t)))
    (hV : ∀ᶠ y in 𝓝 (γ t), ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) y)
    (hEq : ∀ᶠ y in 𝓝 (γ t), y ∈ Y ↔ ∃ i, (c y).2.1 i = 0)
    (hTan : ∀ᶠ y in 𝓝 (γ t), y ∈ Y → v y ∈ tangentOfVanishingIdeal (I := I) Y y)
    (hD : ∀ᶠ u in 𝓝 t, HasMFDerivAt 𝓘(ℝ,ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u)))) :
    ∀ᶠ u in 𝓝 t, γ u ∈ Y := by
  let x := γ t
  obtain ⟨i,hi⟩ := hEq.self_of_nhds.mp htY
  let d : E J K →L[ℝ] ℂ := coord i
  have hxN : d (c x) = 0 := hi
  have hTγ : Tendsto γ (𝓝 t) (𝓝 x) := hD.self_of_nhds.1
  obtain ⟨S,hS,hReg⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by decide)).mp hC
  have hIC : ∀ᶠ z in 𝓝 (c x), ContMDiffAt 𝓘(ℝ,E J K) I 1 c.symm z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp hCi
  have hSrc : ∀ᶠ y in 𝓝 x, y ∈ c.source := c.open_source.mem_nhds ht
  have hNS : ∀ᶠ y in 𝓝 x, y ∈ S := hS
  have hAll := hSrc.and (hNS.and ((hEq.and hTan).and (hV.and
    ((c.continuousAt ht).eventually hIC))))
  obtain ⟨U,hU,hUo,hxU⟩ := mem_nhds_iff.mp hAll
  let e := c.restrOpen U hUo
  have hxE : x ∈ e.source := ⟨ht,hxU⟩
  have heSmooth : ContMDiffOn I 𝓘(ℝ,E J K) 2 e e.source := hReg.mono (fun _ hy => (hU hy.2).2.1)
  let w := chartVectorFieldPullback e v
  have hw (z : E J K) (hz : z ∈ e.target) : ContDiffAt ℝ 1 w z := by
    have hy : e.symm z ∈ e.source := e.map_target hz
    have hci : ContMDiffAt 𝓘(ℝ,E J K) I 1 e.symm z := by
      have h : ContMDiffAt 𝓘(ℝ,E J K) I 1 e.symm (e (e.symm z)) := (hU hy.2).2.2.2.2
      rwa [e.right_inv hz] at h
    exact chartVectorFieldPullback_contDiffAt e v hz heSmooth hci (hU hy.2).2.2.2.1
  have hSimple (z : E J K) (hz : z ∈ e.target) (hz₀ : z.2.1 i = 0)
      (hz₁ : ∀ j, j ≠ i → z.2.1 j ≠ 0) : d (w z) = 0 := by
    let y := e.symm z
    have hy : y ∈ e.source := e.map_target hz
    have heq : e y = z := e.right_inv hz
    have hyY : y ∈ Y := (hU hy.2).2.2.1.1.mpr ⟨i,heq.symm ▸ hz₀⟩
    have hn (j : {j : J // j ≠ i}) : ∀ᶠ y' in 𝓝 y, (c y').2.1 j.val ≠ 0 := by
      have hcont : ContinuousAt (fun y' => (c y').2.1 j.val) y :=
        (continuous_apply j.val).continuousAt.comp
          (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp (c.continuousAt hy.1)))
      have hNe : (c y).2.1 j.val ≠ 0 := by
        change (e y).2.1 j.val ≠ 0
        rw [heq]
        exact hz₁ j.val j.property
      exact hcont.eventually (isClosed_singleton.isOpen_compl.mem_nhds hNe)
    have hVan : ∀ᶠ y' in 𝓝[Y] y, (d ∘ e) y' = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hy.2),self_mem_nhdsWithin,
        (Filter.eventually_all.mpr hn).filter_mono nhdsWithin_le_nhds] with y' hy'U hy'Y hn'
      obtain ⟨j,hj⟩ := (hU hy'U).2.2.1.1.mp hy'Y
      have hji : j = i := by
        by_contra hne
        exact hn' ⟨j,hne⟩ hj
      change (c y').2.1 i = 0
      rwa [hji] at hj
    have hce := ((heSmooth y hy).contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    have hd := d.contMDiff.mdifferentiableAt (x := e y) (by decide : (ω : ℕ∞ω) ≠ 0)
    have h := tangentOfVanishingIdeal_apply ((hU hy.2).2.2.1.2 hyY) (d ∘ e) (hd.comp y hce) hVan
    rw [mfderiv_comp y hd hce,mfderiv_eq_fderiv,d.hasFDerivAt.fderiv] at h
    exact h
  have hZero (z : E J K) (hz : z ∈ e.target) (hz₀ : d z = 0) : d (w z) = 0 := by
    let k (a : J → ℂ) : E J K := (z.1,(a,z.2.2))
    have hk : Continuous k := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have heq : k z.2.1 = z := Prod.ext rfl (Prod.eta _)
    have hcont : ContinuousAt (d ∘ w ∘ k) z.2.1 :=
      d.continuous.continuousAt.comp ((heq.symm ▸ (hw z hz).continuousAt).comp hk.continuousAt)
    exact coordinateBranch_vanishes_of_simplePoints i (d ∘ w ∘ k) hz₀ 0 hcont <|
      ((hk.continuousAt (x := z.2.1)).eventually (heq.symm ▸ e.open_target.mem_nhds hz)).mono
        (fun a ha h => hSimple (k a) ha h.1 h.2)
  obtain ⟨L,T,hT,hL⟩ := (hw _ (e.map_source hxE)).exists_lipschitzOnWith
  have hWt := eventually_linearLevel_norm_le d (insert i) (coord_insert i) hxN
    (inter_mem hT (e.open_target.mem_nhds (e.map_source hxE))) (hL.mono inter_subset_left)
    (fun z hz hz₀ => hZero z hz.2 hz₀)
  have hFlow : Tendsto (e ∘ γ) (𝓝 t) (𝓝 (e x)) := (e.continuousAt hxE).tendsto.comp hTγ
  have hD' : ∀ᶠ u in 𝓝 t, HasDerivAt (d ∘ e ∘ γ) (d (w (e (γ u)))) u := by
    filter_upwards [hD,hTγ.eventually (e.open_source.mem_nhds hxE)] with u hu huE
    have heD := ((heSmooth _ huE).contMDiffAt (e.open_source.mem_nhds huE)).mdifferentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    exact d.hasFDerivAt.comp_hasDerivAt u (chartVectorFieldPullback_hasDerivAt e v γ u huE heD hu)
  have hZero' := eventually_zero_of_norm_deriv_le (u' := fun u => d (w (e (γ u)))) hxN hD' (hFlow.eventually hWt)
  filter_upwards [hZero',hTγ.eventually hEq] with u hu huY
  exact huY.mpr ⟨i,hu⟩

#print axioms eventually_mem_unlabelledBoundary_of_integralCurve

end
end MumfordUpstream.RelativeBoundaryCoordinates
