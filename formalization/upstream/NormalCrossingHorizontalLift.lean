import MumfordUpstream.ChartVectorFieldPushforward
import MumfordUpstream.VanishingIdealTangentSpace
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A coordinate translation in the parameter direction lifts to a
smooth tangent field preserving every coordinate boundary. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter Function Mumford.Cubic
open scoped Manifold Topology ContDiff

noncomputable section

variable {E F H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem normalChart_horizontalTangent
    (c : OpenPartialHomeomorph (ℂ × F) M)
    (b : M → ℂ) (Y : J → Set M) (n : J → F → ℂ) (θ : ℂ) {x : M} (hx : x ∈ c.target)
    (hc : ContMDiffOn 𝓘(ℝ,ℂ × F) I 2 c c.source)
    (hci : ContMDiffAt I 𝓘(ℝ,ℂ × F) 1 c.symm x)
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b x)
    (hParam : ∀ u ∈ c.source, b (c u) = u.1)
    (hBoundary : ∀ i u, u ∈ c.source → (c u ∈ Y i ↔ n i u.2 = 0)) :
    let v := chartVectorFieldPushforward (I := I) c (fun _ => (θ,0))
    ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x ∧
    mfderiv I 𝓘(ℝ,ℂ) b x (v x) = θ ∧
    ∀ i, x ∈ Y i → v x ∈ tangentOfVanishingIdeal (I := I) (Y i) x := by
  let v := chartVectorFieldPushforward (I := I) c (fun _ => (θ,0))
  let p := c.symm x
  let l (t : ℝ) := p + t • (θ,0)
  let γ := c ∘ l
  have hp : p ∈ c.source := c.map_target hx
  have hl (t : ℝ) : HasDerivAt l (θ,0) t := by
    simpa [l] using (((hasDerivAt_id t).smul_const (θ, (0 : F))).const_add p)
  have h0 : l 0 = p := by simp [l]
  have hγ₀ : γ 0 = x := by
    change c (l 0) = x
    rw [h0,c.right_inv hx]
  have hl₀ : ∀ᶠ t in 𝓝 0, l t ∈ c.source :=
    (hl 0).continuousAt.eventually (c.open_source.mem_nhds (h0.symm ▸ hp))
  have hγ : HasMFDerivAt 𝓘(ℝ,ℝ) I γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ 0))) :=
    chartVectorFieldPushforward_hasMFDerivAt c (fun _ => (θ,0)) (hc.of_le (by decide))
      l 0 (h0.symm ▸ hp) (hl 0)
  have hD : HasDerivAt (b ∘ γ) (mfderiv I 𝓘(ℝ,ℂ) b x (v x)) 0 := by
    have hb' : MDifferentiableAt I 𝓘(ℝ,ℂ) b (γ 0) := hγ₀.symm ▸ hb
    let D : ℝ →L[ℝ] ℂ := (mfderiv I 𝓘(ℝ,ℂ) b (γ 0)) ∘L
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ 0)))
    have h : HasFDerivAt (b ∘ γ) D 0 :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hb'.hasMFDerivAt.comp 0 hγ)
    have h' : HasDerivAt (b ∘ γ) (D (1 : ℝ)) 0 := h.hasDerivAt
    apply h'.congr_deriv
    change mfderiv I 𝓘(ℝ,ℂ) b (γ 0)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ 0))) (1 : ℝ)) = mfderiv I 𝓘(ℝ,ℂ) b x (v x)
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,hγ₀]
  have hFormula : b ∘ γ =ᶠ[𝓝 0] (fun t : ℝ => p.1 + t • θ) := by
    filter_upwards [hl₀] with t ht
    exact hParam (l t) ht
  have hp₁ : HasDerivAt (fun t : ℝ => p.1 + t • θ) θ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add p.1)
  refine ⟨chartVectorFieldPushforward_contMDiffAt c _ hx hc hci contDiffAt_const,
    (hD.congr_of_eventuallyEq hFormula.symm).unique hp₁,fun i hi => ?_⟩
  have hN : n i p.2 = 0 := (hBoundary i p hp).mp ((c.right_inv hx).symm ▸ hi)
  have hY : ∀ᶠ t in 𝓝 0, γ t ∈ Y i := by
    filter_upwards [hl₀] with t ht
    apply (hBoundary i (l t) ht).mpr
    simpa [l] using hN
  exact hγ₀ ▸ tangentOfVanishingIdeal_of_curve γ 0 (v (γ 0)) hγ hY

theorem normalChart_exists_localHorizontalTangent
    (c : OpenPartialHomeomorph M (ℂ × F))
    (b : M → ℂ) (Y : J → Set M) (n : J → F → ℂ) (θ : ℂ) {x : M} (hx : x ∈ c.source)
    (hC : ContMDiffAt I 𝓘(ℝ,ℂ × F) 1 c x)
    [IsManifold I 2 M]
    (hCi : ContMDiffAt 𝓘(ℝ,ℂ × F) I 2 c.symm (c x))
    (hParam : ∀ᶠ y in 𝓝 x, b y = (c y).1)
    (hBoundary : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ Y i ↔ n i (c y).2 = 0) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : x ∈ U) (v : (y : M) → TangentSpace I y),
      (∀ y ∈ U, ContMDiffAt I I.tangent 1 (fun z => (⟨z,v z⟩ : TangentBundle I M)) y) ∧
      ∀ y ∈ U, mfderiv I 𝓘(ℝ,ℂ) b y (v y) = θ ∧
        ∀ i, y ∈ Y i → v y ∈ tangentOfVanishingIdeal (I := I) (Y i) y := by
  have hC' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ,ℂ × F) 1 c y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp hC
  have hCi' : ∀ᶠ z in 𝓝 (c x), ContMDiffAt 𝓘(ℝ,ℂ × F) I 2 c.symm z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp hCi
  have hAt : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧
      ContMDiffAt I 𝓘(ℝ,ℂ × F) 1 c y ∧ ContMDiffAt 𝓘(ℝ,ℂ × F) I 2 c.symm (c y) ∧
      b y = (c y).1 ∧ ∀ i, y ∈ Y i ↔ n i (c y).2 = 0 :=
    Filter.Eventually.and (c.open_source.mem_nhds hx)
      (hC'.and (((c.continuousAt hx).eventually hCi').and (hParam.and hBoundary)))
  obtain ⟨U,hU,hOpen,hxU⟩ := mem_nhds_iff.mp hAt
  let e := (c.restr U).symm
  have hTarget : e.target = U := by
    change (c.restr U).source = U
    rw [c.restr_source' U hOpen,inter_eq_right]
    exact fun _ hy => (hU hy).1
  have hs (z : ℂ × F) (hz : z ∈ e.source) : e z ∈ U :=
    hTarget ▸ e.map_source hz
  have hMaps (z : ℂ × F) (hz : z ∈ e.source) : c (e z) = z :=
    e.left_inv hz
  have hSmooth : ContMDiffOn 𝓘(ℝ,ℂ × F) I 2 e e.source := by
    intro z hz
    have hReg := (hU (hs z hz)).2.2.1
    rw [hMaps z hz] at hReg
    exact hReg.contMDiffWithinAt
  let v := chartVectorFieldPushforward (I := I) e (fun _ => (θ,0))
  have hLocal (y : M) (hy : y ∈ U) :=
    normalChart_horizontalTangent e b Y n θ (hTarget.symm ▸ hy) hSmooth (hU hy).2.1
      (by
        apply MDifferentiableAt.congr_of_eventuallyEq
        · exact ((ContinuousLinearMap.fst ℝ ℂ F).contMDiff.contMDiffAt.comp y
            (hU hy).2.1).mdifferentiableAt one_ne_zero
        · filter_upwards [hOpen.mem_nhds hy] with z hz
          exact (hU hz).2.2.2.1)
      (fun z hz => ((hU (hs z hz)).2.2.2.1).trans (congrArg Prod.fst (hMaps z hz)))
      (fun i z hz => ((hU (hs z hz)).2.2.2.2 i).trans
        (Iff.of_eq (congrArg (fun w : ℂ × F => n i w.2 = 0) (hMaps z hz))))
  exact ⟨U,hOpen,hxU,v,fun y hy => (hLocal y hy).1,fun y hy => (hLocal y hy).2⟩

#print axioms normalChart_horizontalTangent
#print axioms normalChart_exists_localHorizontalTangent

end
end MumfordUpstream.RelativeBoundaryCoordinates
