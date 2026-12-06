import MumfordUpstream.AutonomousLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! On a manifold, local solutions of a continuously differentiable vector
field depend continuously on the initial point and the time. -/

namespace Mumford.Cubic

open Function Set Filter Metric
open scoped Manifold Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_chartIntegralCurve {x₀ : M}
    (v : (x : M) → TangentSpace I x) (f : ℝ → E) (t : ℝ)
    (hmem : f t ∈ interior (extChartAt I x₀).target)
    (h : HasDerivAt f
      (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
        ((extChartAt I x₀).symm (f t)) (v ((extChartAt I x₀).symm (f t)))) t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) I ((extChartAt I x₀).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (f t)))) := by
  let xₜ : M := (extChartAt I x₀).symm (f t)
  have hm := interior_subset hmem
  have ht₁ := mem_preimage.mp <|
    mem_of_mem_of_subset hm (extChartAt I x₀).target_subset_preimage_source
  have ht₂ := mem_extChartAt_source (I := I) xₜ
  refine ⟨(continuousAt_extChartAt_symm'' hm).comp h.continuousAt,?_⟩
  apply HasDerivWithinAt.hasFDerivWithinAt
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ) t
  rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := v xₜ) ht₂,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨ht₂, ht₁⟩, ht₂⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hmem⟩
  rw [← (extChartAt I x₀).right_inv hm]
  exact hasFDerivWithinAt_tangentCoordChange ⟨ht₁, ht₂⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- A continuously differentiable vector field has a jointly continuous family
of integral curves for initial points in a neighborhood of an interior point. -/
theorem manifoldLocalFlow_continuous {x₀ : M} (v : (x : M) → TangentSpace I x)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : x₀ ∈ U) (ε : ℝ) (_ : 0 < ε)
      (Φ : U → ℝ → M),
      ContinuousOn (fun p : U × ℝ => Φ p.1 p.2) (univ ×ˢ Ioo (-ε) ε) ∧
      (∀ x : U, Φ x 0 = x.val) ∧
      ∀ x : U, IsMIntegralCurveOn (Φ x) v (Ioo (-ε) ε) := by
  let ch := extChartAt I x₀
  let V (z : E) := tangentCoordChange I (ch.symm z) x₀ (ch.symm z) (v (ch.symm z))
  rw [contMDiffAt_iff] at hv
  have hV : ContDiffAt ℝ 1 V (ch x₀) :=
    (hv.2.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨a,ha,r,hr,P,hP₀,hPd⟩ := autonomousLocalFlow_continuous V (ch x₀) hV
  have ha' : -a ≤ a := by linarith
  let z₀ : closedBall (ch x₀) r := ⟨ch x₀,mem_closedBall_self r.property⟩
  let F (p : closedBall (ch x₀) r × ℝ) := P (p.1,projIcc (-a) a ha' p.2)
  have hF : Continuous F :=
    P.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hF₀ : F (z₀,0) = ch x₀ := by
    simpa only [F,projIcc_of_mem ha' (show (0 : ℝ) ∈ Icc (-a) a by constructor <;> linarith)] using hP₀ z₀
  have hx' : ch x₀ ∈ interior ch.target := (I.isInteriorPoint_iff).mp hx
  have hnear : F ⁻¹' interior ch.target ∈ 𝓝 (z₀,(0 : ℝ)) := by
    apply hF.continuousAt.preimage_mem_nhds
    rw [hF₀]
    exact isOpen_interior.mem_nhds hx'
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min d a
  have hε : 0 < ε := lt_min hd ha
  let U := ch.source ∩ ch ⁻¹' ball (ch x₀) (min d (r : ℝ))
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hs := (isOpen_extChartAt_source (I := I) x₀).mem_nhds hx.1
    have hc := ((continuousOn_extChartAt (I := I) x₀) x hx.1).continuousAt hs
    exact inter_mem hs (hc.preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))
  have hux : x₀ ∈ U := ⟨mem_extChartAt_source (I := I) x₀,mem_ball_self (lt_min hd hr)⟩
  let ρ (x : U) : closedBall (ch x₀) r := ⟨ch x.val,
    ((mem_ball.mp x.property.2).trans_le (min_le_right _ _)).le⟩
  have hρ : Continuous ρ := ((continuousOn_extChartAt (I := I) x₀).comp_continuous continuous_subtype_val
    (fun x => x.property.1)).subtype_mk _
  have hFtarget (x : U) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      F (ρ x,t) ∈ interior ch.target := by
    apply hd'
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨(mem_ball.mp x.property.2).trans_le (min_le_left _ _),?_⟩
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact ⟨(neg_le_neg (min_le_left d a)).trans_lt ht.1, ht.2.trans_le (min_le_left d a)⟩
  let Φ (x : U) (t : ℝ) := ch.symm (F (ρ x,t))
  have hFP : Continuous (fun p : U × ℝ => F (ρ p.1,p.2)) :=
    hF.comp ((hρ.comp continuous_fst).prodMk continuous_snd)
  refine ⟨U,hU,hux,ε,hε,Φ,(continuousOn_extChartAt_symm (I := I) x₀).comp hFP.continuousOn
    (fun p hp => interior_subset (hFtarget p.1 p.2 hp.2)),?_,?_⟩
  · intro x
    dsimp only [Φ,F]
    rw [projIcc_of_mem ha' (show (0 : ℝ) ∈ Icc (-a) a by constructor <;> linarith),hP₀]
    exact ch.left_inv x.property.1
  · intro x t ht
    have ht' : t ∈ Ioo (-a) a :=
      ⟨(neg_le_neg (min_le_right d a)).trans_lt ht.1,ht.2.trans_le (min_le_right d a)⟩
    have h := hPd (ρ x) t ht'
    change HasDerivAt (fun s => F (ρ x,s)) (V (P (ρ x,⟨t,⟨ht'.1.le,ht'.2.le⟩⟩))) t at h
    have he : P (ρ x,⟨t,⟨ht'.1.le,ht'.2.le⟩⟩) = F (ρ x,t) := by
      dsimp only [F]
      rw [projIcc_of_mem ha' ⟨ht'.1.le,ht'.2.le⟩]
    rw [he] at h
    exact (hasMFDerivAt_chartIntegralCurve v _ _ (hFtarget x t ht) h).hasMFDerivWithinAt

#print axioms manifoldLocalFlow_continuous

end
end Mumford.Cubic
