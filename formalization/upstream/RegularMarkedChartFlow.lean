import MumfordUpstream.MarkedMotionFromCoordinates
import MumfordUpstream.ChartLevelTangency
import MumfordUpstream.LinearLevelLocalFlow

/-! Near each regular point of the marked family, integrate the
horizontal tangent field on the actual local level set. -/

namespace Mumford.Cubic

open Function Set Filter
open scoped Manifold

noncomputable section

variable {E F H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

set_option maxHeartbeats 3000000 in
theorem exists_regularMarkedChartMotion
    (c : OpenPartialHomeomorph E M) (Y : Set M) (b : M → ℂ) (mark : Y → Option J)
    (v : (x : M) → TangentSpace I x) (θ : ℂ) (x₀ : Y) {U : Set E} (hU : IsOpen U)
    (hx : x₀.val ∈ c.target) (hx₀ : c.symm x₀.val ∈ U) (hUc : U ⊆ c.source)
    (hC : ContMDiffOn 𝓘(ℝ,E) I 1 c c.source)
    (hCi : ContMDiffOn I 𝓘(ℝ,E) 2 c.symm c.target)
    (hB : ContMDiff I 𝓘(ℝ,ℂ) 1 b)
    (hV : ContMDiffAt I I.tangent 1 (fun y => (⟨y,v y⟩ : TangentBundle I M)) x₀.val)
    (d : E →L[ℝ] ℂ) (j : ℂ →L[ℝ] E) (hj : ∀ y, d (j y) = y)
    (b₀ : E →L[ℝ] ℂ) (hBc : ∀ z ∈ c.source, b (c z) = b₀ z)
    (hY : ∀ z ∈ c.source, c z ∈ Y ↔ d z = 0)
    (hReg : ∀ z ∈ U, ∀ hy : c z ∈ Y, mark ⟨c z,hy⟩ = none)
    (hTan : ∀ z ∈ U, c z ∈ Y →
      v (c z) ∈ tangentOfVanishingIdeal Y (c z) ∧ mfderiv I 𝓘(ℝ,ℂ) b (c z) (v (c z)) = θ) :
    ∃ P : MarkedLocalMotion (b ∘ Subtype.val) mark Subtype.val v θ, x₀ ∈ P.source := by
  let z₀ := c.symm x₀.val
  let w := chartVelocityPullback c v
  have hC' (z : E) (hz : z ∈ c.source) :=
    (hC z hz).contMDiffAt (c.open_source.mem_nhds hz)
  have hCi' (z : M) (hz : z ∈ c.target) : MDifferentiableAt I 𝓘(ℝ,E) c.symm z :=
    ((hCi z hz).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by decide)
  have hw : ContDiffAt ℝ 1 w z₀ := chartVelocityPullback_contDiffAt c v (hUc hx₀)
    (hC' _ (hUc hx₀)) hCi (by rw [show c z₀ = x₀.val from c.right_inv hx]; exact hV)
  have ht (z : E) (hz : z ∈ U) (hdz : d z = 0) : d (w z) = 0 ∧ b₀ (w z) = θ := by
    have hz' := hUc hz
    have hYz := (hY z hz').mpr hdz
    have hTang := hTan z hz hYz
    have hi := hCi' (c z) (c.map_source hz')
    refine ⟨chartLevel_normalVelocity c d Y v hz' hi ?_ hTang.1,?_⟩
    · intro y hy hyY
      exact (hY _ (c.map_target hy)).mp (by rwa [c.right_inv hy])
    · rw [chart_baseDerivative_pullback c b b₀ v hz' ((hC' z hz').mdifferentiableAt one_ne_zero)
        hi ((hB (c z)).mdifferentiableAt one_ne_zero) hBc]
      exact hTang.2
  obtain ⟨V,hVOpen,hV₀,T,hT,Φ,hΦ,hInit,hPhi⟩ := exists_linearLevelFlow d j hj b₀ θ w hw hU hx₀ ht
  let W : Set Y := {x | x.val ∈ c.target ∧ c.symm x.val ∈ V ∩ U}
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hn := (c.open_target.preimage continuous_subtype_val).mem_nhds hx.1
    have hcs : ContinuousAt (fun x : Y => c.symm x.val) x :=
      ((c.continuousOn_symm _ hx.1).continuousAt (c.open_target.mem_nhds hx.1)).comp continuous_subtype_val.continuousAt
    exact inter_mem hn (hcs.preimage_mem_nhds ((hVOpen.inter hU).mem_nhds hx.2))
  have hW₁ (x : W) : x.val.val ∈ c.target := x.property.1
  have hW₂ (x : W) : c.symm x.val.val ∈ V := x.property.2.1
  let ρ (x : W) : V := ⟨c.symm x.val.val,hW₂ x⟩
  have hρ₀ (x : W) : d (ρ x).val = 0 :=
    (hY _ (c.map_target (hW₁ x))).mp (by rw [c.right_inv (hW₁ x)]; exact x.val.property)
  have hρ (x : W) (t : ℝ) (ht : t ∈ Ioo (-T) T) := hPhi (ρ x) (hρ₀ x) t ht
  have hΦY (x : W) (t : ℝ) (ht : t ∈ Ioo (-T) T) : c (Φ (ρ x) t) ∈ Y :=
    (hY _ (hUc (hρ x t ht).1)).mpr (hρ x t ht).2.1
  refine ⟨markedLocalMotion_of_coordinateFlow c Y b mark v θ W hW V hW₁ hW₂ T hT Φ hΦ.continuousOn hInit
    hΦY (fun x t ht => hUc (hρ x t ht).1) ?_ ?_ w hC ?_,⟨hx,hV₀,hx₀⟩⟩
  · intro x t ht
    change b (c (Φ (ρ x) t)) = b x.val.val + t • θ
    rw [hBc _ (hUc (hρ x t ht).1),(hρ x t ht).2.2.1,← hBc _ (c.map_target (hW₁ x)),
      c.right_inv (hW₁ x)]
  · intro x t ht
    have hin := hReg (c.symm x.val.val) x.property.2.2
    have hEq : (⟨c (c.symm x.val.val),by rw [c.right_inv (hW₁ x)]; exact x.val.property⟩ : Y) = x.val :=
      Subtype.ext (c.right_inv (hW₁ x))
    have hin' : mark x.val = none := hEq ▸ hin _
    exact (hReg _ (hρ x t ht).1 _).trans hin'.symm
  · intro x _ t ht
    let z := Φ (ρ x) t
    have hz := hUc (hρ x t ht).1
    have hInv := chartVelocityPullback_pushforward c v (c.map_source hz)
      (by rw [c.left_inv hz]; exact (hC' _ hz).mdifferentiableAt one_ne_zero) (hCi' _ (c.map_source hz))
    exact ⟨(hρ x t ht).2.2.2,hInv.symm⟩

#print axioms exists_regularMarkedChartMotion

end
end Mumford.Cubic
